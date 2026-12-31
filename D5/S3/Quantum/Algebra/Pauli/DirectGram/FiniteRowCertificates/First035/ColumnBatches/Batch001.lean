/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First035/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First035/ColumnBatches/Batch001.coefficient_1752_1726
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1752_1726 :
    rowColumnCheck integerGrams directData pair1752 1726 = true :=
  row_decoded_column integerGrams directData pair1752 pair1726 1726 pair_query1726.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1752 pair1726 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1752 pair1726 35 37 34 43 0 0 0 0 0 pair_query1752.permutations pair_query1726.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1752 pair1726 1752 1726 101 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1752 pair_query1726 holo_map101 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    34 43 37 64 1 26 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2379 ordered_query2918 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1057 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 43 34 37 37 3 3 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2388 ordered_query2315 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 34 43 35 37 3 7 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2513 ordered_query2916
    First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 43 34 35 64 1 7 36 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query2522 ordered_query2313 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0316 (by decide +kernel) )) scalar065_10)

theorem coefficient_1752_1752 :
    rowColumnCheck integerGrams directData pair1752 1752 = true :=
  row_decoded_column integerGrams directData pair1752 pair1752 1752 pair_query1752.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1752 pair1752 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1752 pair1752 35 37 35 37 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query1752.permutations
    pair_query1752.permutations (row_hnum_of_cached_queries integerGrams directData pair1752 pair1752 1752 1752 101 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query1752
    pair_query1752 holo_map101 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 35 37 37 0 0 35 37 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query2380 ordered_query2516 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2382 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 37 35 37 101 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query2382 ordered_query2382 First066Data.first066_mixed_map101
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 35 37 35 101 3 7 7 18 1 1 64682748180780454786809397650
    64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query2514 ordered_query2514 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 37 35 35 0 0 37 35 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2516 ordered_query2380
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2514 (by decide +kernel) )) scalar036_03)

theorem coefficient_1752_1787 :
    rowColumnCheck integerGrams directData pair1752 1787 = true :=
  row_decoded_column integerGrams directData pair1752 pair1787 1787 pair_query1787.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1752 pair1787 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1752 pair1787 35 37 36 41 0 0 0 0 0 pair_query1752.permutations pair_query1787.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1752 pair1787 1752 1787 101 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1752 pair_query1787 holo_map101 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    36 41 37 4 1 26 17 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2381 ordered_query2784 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1057 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 41 36 37 97 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2386 ordered_query2449 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 36 41 35 97 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2515 ordered_query2782
    First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 41 36 35 4 1 7 36 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2520 ordered_query2447 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0316 (by decide +kernel) )) scalar065_10)

theorem coefficient_1752_2172 :
    rowColumnCheck integerGrams directData pair1752 2172 = true :=
  row_decoded_column integerGrams directData pair1752 pair2172 2172 pair_query2172.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1752 pair2172 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1752 pair2172 35 37 52 66 0 0 0 0 0 pair_query1752.permutations pair_query2172.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1752 pair2172 1752 2172 101 3 2 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1752 pair_query2172 holo_map101 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 52
    66 37 49 2 6 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2397 ordered_query4459 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0193 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 66 52 37 84 2 7 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2411 ordered_query3521 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0217 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 52 66 35 84 2 24 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2531 ordered_query4457
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0688 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 66 52 35 49 2 20 15 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2545 ordered_query3519 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0575 (by decide +kernel) )) scalar065_10)

theorem coefficient_1752_2218 :
    rowColumnCheck integerGrams directData pair1752 2218 = true :=
  row_decoded_column integerGrams directData pair1752 pair2218 2218 pair_query2218.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1752 pair2218 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1752 pair2218 35 37 56 62 0 0 0 0 0 pair_query1752.permutations pair_query2218.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1752 pair2218 1752 2218 101 3 2 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1752 pair_query2218 holo_map101 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 56
    62 37 85 2 7 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2401 ordered_query4191 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0221 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 62 56 37 48 2 6 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2407 ordered_query3789 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 56 62 35 48 2 24 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2535 ordered_query4189
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0687 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 62 56 35 85 2 20 16 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2541 ordered_query3787 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0576 (by decide +kernel) )) scalar065_10)

theorem coefficient_1753_0604 :
    rowColumnCheck integerGrams directData pair1753 604 = true :=
  row_decoded_column integerGrams directData pair1753 pair0604 604 pair_query0604.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1753 pair0604 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1753
    pair0604 35 38 9 46 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1753.permutations pair_query0604.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1753 pair0604 1753 604 109 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1753 pair_query0604 holo_map109
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 9 46 38 40 2 12 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2354 ordered_query3120 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0350 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 46
    9 38 69 2 7 2 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2391 ordered_query0641 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0198 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 9 46 35 69 2 11 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2555
    ordered_query3117 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0324 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 46 9 35 40 2 5 3 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2592 ordered_query0638 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0143 (by decide +kernel) )) scalar036_00)

theorem coefficient_1753_1623 :
    rowColumnCheck integerGrams directData pair1753 1623 = true :=
  row_decoded_column integerGrams directData pair1753 pair1623 1623 pair_query1623.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1753 pair1623 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1753
    pair1623 35 38 31 42 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1753.permutations pair_query1623.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1753 pair1623 1753 1623 109 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1753 pair_query1623 holo_map109
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 31 42 38 76 2 13 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2376 ordered_query2852 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0378 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 42 31 38 33 2 6 2 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2387 ordered_query2115 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 31 42 35 33 2 11 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2577
    ordered_query2849 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 42 31 35 76 2 5 4 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2588 ordered_query2112 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0144
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1753_1753 :
    rowColumnCheck integerGrams directData pair1753 1753 = true :=
  row_decoded_column integerGrams directData pair1753 pair1753 1753 pair_query1753.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1753 pair1753 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1753
    pair1753 35 38 35 38 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1753.permutations pair_query1753.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1753 pair1753 1753 1753 109 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1753 pair_query1753 holo_map109
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 35 38 38 0 0 35 38 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query2380 ordered_query2584 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 38
    35 38 109 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2383 ordered_query2383 mixed_map109 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 35 38 35 109 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2581
    ordered_query2581 mixed_map109 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 38 35 35 0 0 38 35 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query2584 ordered_query2380 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2581 (by decide +kernel) )) scalar036_04)

theorem coefficient_1754_0661 :
    rowColumnCheck integerGrams directData pair1754 661 = true :=
  row_decoded_column integerGrams directData pair1754 pair0661 661 pair_query0661.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1754 pair0661 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1754
    pair0661 35 39 10 46 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1754.permutations pair_query0661.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1754 pair0661 1754 661 237 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1754 pair_query0661 holo_map237
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 10 46 39 168 2 12 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2355 ordered_query3121 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0350 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 46
    10 39 69 2 7 3 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2391 ordered_query0709 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 10 46 35 69 2 12 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2623
    ordered_query3117 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0352 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 46 10 35 168 2 5 3 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2659 ordered_query0705 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0143 (by decide +kernel) )) scalar036_00)

theorem coefficient_1754_1658 :
    rowColumnCheck integerGrams directData pair1754 1658 = true :=
  row_decoded_column integerGrams directData pair1754 pair1658 1658 pair_query1658.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1754 pair1658 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1754
    pair1658 35 39 32 42 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1754.permutations pair_query1658.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1754 pair1658 1754 1658 237 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1754 pair_query1658 holo_map237
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 32 42 39 204 2 13 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2377 ordered_query2853 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0378 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 42 32 39 33 2 6 3 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2387 ordered_query2183 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 32 42 35 33 2 12 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2645
    ordered_query2849 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0351 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 42 32 35 204 2 5 4 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2655 ordered_query2179 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0144
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1754_1754 :
    rowColumnCheck integerGrams directData pair1754 1754 = true :=
  row_decoded_column integerGrams directData pair1754 pair1754 1754 pair_query1754.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1754 pair1754 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1754
    pair1754 35 39 35 39 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1754.permutations pair_query1754.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1754 pair1754 1754 1754 237 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1754 pair_query1754 holo_map237
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 35 39 39 0 0 35 39 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query2380 ordered_query2652 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2384 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 39
    35 39 237 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2384 ordered_query2384 mixed_map237 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 35 39 35 237 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2648
    ordered_query2648 mixed_map237 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 39 35 35 0 0 39 35 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query2652 ordered_query2380 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2648 (by decide +kernel) )) scalar036_04)

theorem coefficient_1755_0717 :
    rowColumnCheck integerGrams directData pair1755 717 = true :=
  row_decoded_column integerGrams directData pair1755 pair0717 717 pair_query0717.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1755 pair0717 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1755
    pair0717 35 40 11 46 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1755.permutations pair_query0717.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1755 pair0717 1755 717 229 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1755 pair_query0717 holo_map229
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 11 46 40 160 2 12 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2356 ordered_query3122 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0350 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 46
    11 40 69 2 7 4 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2391 ordered_query0777 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 11 46 35 69 2 13 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2691
    ordered_query3117 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0380 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 46 11 35 160 2 5 3 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2726 ordered_query0772 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0143 (by decide +kernel) )) scalar036_00)

theorem coefficient_1755_1692 :
    rowColumnCheck integerGrams directData pair1755 1692 = true :=
  row_decoded_column integerGrams directData pair1755 pair1692 1692 pair_query1692.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1755 pair1692 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1755
    pair1692 35 40 33 42 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1755.permutations pair_query1692.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1755 pair1692 1755 1692 229 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1755 pair_query1692 holo_map229
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 33 42 40 196 2 13 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2378 ordered_query2854 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0378 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 42 33 40 33 2 6 4 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2387 ordered_query2251 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 33 42 35 33 2 13 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2713
    ordered_query2849 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0379 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 42 33 35 196 2 5 4 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2722 ordered_query2246 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0144
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1755_1755 :
    rowColumnCheck integerGrams directData pair1755 1755 = true :=
  row_decoded_column integerGrams directData pair1755 pair1755 1755 pair_query1755.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1755 pair1755 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1755
    pair1755 35 40 35 40 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1755.permutations pair_query1755.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1755 pair1755 1755 1755 229 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1755 pair_query1755 holo_map229
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 35 40 40 0 0 35 40 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query2380 ordered_query2720 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2385 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 40
    35 40 229 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2385 ordered_query2385 mixed_map229 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 35 40 35 229 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2715
    ordered_query2715 mixed_map229 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 40 35 35 0 0 40 35 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query2720 ordered_query2380 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2715 (by decide +kernel) )) scalar036_04)

theorem coefficient_1756_0772 :
    rowColumnCheck integerGrams directData pair1756 772 = true :=
  row_decoded_column integerGrams directData pair1756 pair0772 772 pair_query0772.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1756 pair0772 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1756 pair0772 35 41 12 46 0 0 0 0 0 pair_query1756.permutations pair_query0772.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1756 pair0772 1756 772 97 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1756 pair_query0772 holo_map097 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    12 46 41 36 2 18 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2357 ordered_query3123 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0518 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 46 12 41 69 2 7 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2391 ordered_query0845 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 12 46 35 69 2 18 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2759 ordered_query3117 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0520 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 46 12 35 36 2 5 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2793 ordered_query0839
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0149 (by decide +kernel) )) scalar065_10)

theorem coefficient_1756_1266 :
    rowColumnCheck integerGrams directData pair1756 1266 = true :=
  row_decoded_column integerGrams directData pair1756 pair1266 1266 pair_query1266.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1756 pair1266 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1756 pair1266 35 41 22 45 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1756.permutations
    pair_query1266.permutations (row_hnum_of_cached_queries integerGrams directData pair1756 pair1266 1756 1266 97 3 3 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1756
    pair_query1266 holo_map097 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 22 45 41 38 2 26 14 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2367 ordered_query3056 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0742 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    45 22 41 71 3 6 4 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2390 ordered_query1515 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 22 45 35 71 3 9 12 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2769
    ordered_query3050 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 45 22 35 38 2 5 23 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2792 ordered_query1509 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0163
    (by decide +kernel) )) scalar056_02)

theorem coefficient_1756_1552 :
    rowColumnCheck integerGrams directData pair1756 1552 = true :=
  row_decoded_column integerGrams directData pair1756 pair1552 1552 pair_query1552.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1756 pair1552 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1756
    pair1552 35 41 29 44 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1756.permutations pair_query1552.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1756 pair1552 1756 1552 97 3 3 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1756 pair_query1552
    holo_map097 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 29 44 41 6 2 26 14 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query2374 ordered_query2989 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0742 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 44 29 41 103 3 6 4 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2389 ordered_query1984 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0112
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 29 44 35 103 3 9 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2776 ordered_query2983
    mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 44 29 35 6 2 5 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2791 ordered_query1978 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0163 (by decide +kernel) )) scalar056_06)

theorem coefficient_1756_1588 :
    rowColumnCheck integerGrams directData pair1756 1588 = true :=
  row_decoded_column integerGrams directData pair1756 pair1588 1588 pair_query1588.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1756 pair1588 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1756 pair1588 35 41 30 43 0 0 0 0 0 pair_query1756.permutations pair_query1588.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1756 pair1588 1756 1588 97 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1756 pair_query1588 holo_map097 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    30 43 41 68 1 16 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2375 ordered_query2922 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0677 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 43 30 41 37 3 3 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2388 ordered_query2051 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 30 43 35 37 3 8 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2777 ordered_query2916
    First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 43 30 35 68 1 27 6 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2790 ordered_query2045 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1086 (by decide +kernel) )) scalar065_10)

theorem coefficient_1756_1725 :
    rowColumnCheck integerGrams directData pair1756 1725 = true :=
  row_decoded_column integerGrams directData pair1756 pair1725 1725 pair_query1725.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1756 pair1725 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1756
    pair1725 35 41 34 42 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1756.permutations pair_query1725.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1756 pair1725 1756 1725 97 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1756 pair_query1725
    holo_map097 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 34 42 41 64 1 26 27 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query2379 ordered_query2855 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    42 34 41 33 2 6 5 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2387 ordered_query2319 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 34 42 35 33 2 14 15 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2781 ordered_query2849 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0407 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 41 42 34 35 64 1 37 36 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2789 ordered_query2313 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1516 (by decide +kernel) )) scalar036_01)

theorem coefficient_1756_1756 :
    rowColumnCheck integerGrams directData pair1756 1756 = true :=
  row_decoded_column integerGrams directData pair1756 pair1756 1756 pair_query1756.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1756 pair1756 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1756
    pair1756 35 41 35 41 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1756.permutations pair_query1756.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1756 pair1756 1756 1756 97 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1756 pair_query1756 holo_map097
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 35 41 41 0 0 35 41 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2380 ordered_query2788 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2386 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 41
    35 41 97 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2386 ordered_query2386 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 35 41 35 97 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query2782 ordered_query2782 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 41 41 35 35 0 0 41 35 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2788 ordered_query2380 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2782 (by decide +kernel) )) scalar056_13)

theorem coefficient_1756_1783 :
    rowColumnCheck integerGrams directData pair1756 1783 = true :=
  row_decoded_column integerGrams directData pair1756 pair1783 1783 pair_query1783.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1756 pair1783 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1756 pair1783 35 41 36 37 0 0 0 0 0 pair_query1756.permutations pair_query1783.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1756 pair1783 1756 1783 97 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1756 pair_query1783 holo_map097 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    36 37 41 4 1 26 7 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2381 ordered_query2520 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1047 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 37 36 41 101 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2382 ordered_query2453 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 36 37 35 101 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2783 ordered_query2514
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 37 36 35 4 1 17 36 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2784 ordered_query2447 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0716 (by decide +kernel) )) scalar065_10)

theorem coefficient_1756_2186 :
    rowColumnCheck integerGrams directData pair1756 2186 = true :=
  row_decoded_column integerGrams directData pair1756 pair2186 2186 pair_query2186.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1756 pair2186 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1756
    pair2186 35 41 53 66 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1756.permutations pair_query2186.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1756 pair2186 1756 2186 97 3 3 7 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1756 pair_query2186 holo_map097
    holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 53 66 41 53 3 3 17 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query2398 ordered_query4463 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 66
    53 41 84 2 7 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2411 ordered_query3592 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0219 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 53 66 35 84 2 26 16 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query2800 ordered_query4457 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0744 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 41 66 53 35 53 3 14 10 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2813 ordered_query3586 First066Data.first066_mixed_map053
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) )) scalar056_05)

theorem coefficient_1756_2219 :
    rowColumnCheck integerGrams directData pair1756 2219 = true :=
  row_decoded_column integerGrams directData pair1756 pair2219 2219 pair_query2219.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1756 pair2219 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1756 pair2219 35 41 56 63 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1756.permutations
    pair_query2219.permutations (row_hnum_of_cached_queries integerGrams directData pair1756 pair2219 1756 2219 97 3 3 8 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1756
    pair_query2219 holo_map097 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 56 63 41 85 2 7 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2401 ordered_query4262 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    63 56 41 52 3 3 15 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2408 ordered_query3793 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 56 63 35 52 3 16 10 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2803 ordered_query4256 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 41 63 56 35 85 2 22 16 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2810 ordered_query3787 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0632 (by decide +kernel) )) scalar056_02)

theorem coefficient_1757_0046 :
    rowColumnCheck integerGrams directData pair1757 46 = true :=
  row_decoded_column integerGrams directData pair1757 pair0046 46 pair_query0046.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1757 pair0046 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1757 pair0046 35 42 0 46 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query1757.permutations
    pair_query0046.permutations (row_hnum_of_cached_queries integerGrams directData pair1757 pair0046 1757 46 33 2 6 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query1757
    pair_query0046 holo_map033 holo_dim2 holo_nums2 entry_holo2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 0 46 42 100 2 17 14 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2345 ordered_query3124 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0490 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 46 0 42 69 2 7 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2391 ordered_query0042 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 0 46 35 69 2 17 16 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2814 ordered_query3117 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0492 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42
    46 0 35 100 2 5 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2860 ordered_query0035 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0140 (by decide +kernel) )) scalar063_04)

theorem coefficient_1757_0981 :
    rowColumnCheck integerGrams directData pair1757 981 = true :=
  row_decoded_column integerGrams directData pair1757 pair0981 981 pair_query0981.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1757 pair0981 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1757 pair0981 35 42 16 45 0 0 0 0 0 pair_query1757.permutations pair_query0981.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1757 pair0981 1757 981 33 2 6 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1757 pair_query0981 holo_map033 holo_dim2 holo_nums2 entry_holo2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    16 45 42 102 2 25 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2361 ordered_query3057 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0714 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 45 16 42 71 3 6 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2390 ordered_query1114 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 16 45 35 71 3 8 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2830 ordered_query3050 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 45 16 35 102 2 5 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2859 ordered_query1107
    mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0160 (by decide +kernel) )) scalar065_10)

theorem coefficient_1757_1309 :
    rowColumnCheck integerGrams directData pair1757 1309 = true :=
  row_decoded_column integerGrams directData pair1757 pair1309 1309 pair_query1309.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1757 pair1309 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1757 pair1309 35 42 23 44 0 0 0 0 0 pair_query1757.permutations pair_query1309.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1757 pair1309 1757 1309 33 2 6 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1757 pair_query1309 holo_map033 holo_dim2 holo_nums2 entry_holo2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    23 44 42 70 2 25 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2368 ordered_query2990 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0714 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 44 23 42 103 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2389 ordered_query1583 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 23 44 35 103 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2837 ordered_query2983 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 44 23 35 70 2 5 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2858 ordered_query1576 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0160 (by decide +kernel) )) scalar065_10)

theorem coefficient_1757_1582 :
    rowColumnCheck integerGrams directData pair1757 1582 = true :=
  row_decoded_column integerGrams directData pair1757 pair1582 1582 pair_query1582.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1757 pair1582 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1757 pair1582 35 42 30 37 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1757.permutations
    pair_query1582.permutations (row_hnum_of_cached_queries integerGrams directData pair1757 pair1582 1757 1582 33 2 6 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1757
    pair_query1582 holo_map033 holo_dim2 holo_nums2 entry_holo2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 30 37 42 68 1 16 7 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query2375 ordered_query2521 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0647 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    37 30 42 101 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2382 ordered_query2052 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 30 37 35 101 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query2844 ordered_query2514 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 42 37 30 35 68 1 17 6 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2851 ordered_query2045 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0686 (by decide +kernel) )) scalar063_03)

theorem coefficient_1757_1619 :
    rowColumnCheck integerGrams directData pair1757 1619 = true :=
  row_decoded_column integerGrams directData pair1757 pair1619 1619 pair_query1619.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1757 pair1619 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1757 pair1619 35 42 31 38 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1757.permutations
    pair_query1619.permutations (row_hnum_of_cached_queries integerGrams directData pair1757 pair1619 1757 1619 33 2 6 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1757
    pair_query1619 holo_map033 holo_dim2 holo_nums2 entry_holo2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 31 38 42 76 2 13 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2376 ordered_query2588 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0369 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    38 31 42 109 4 2 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2383 ordered_query2119 mixed_map109 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 31 38 35 109 4 4 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2845
    ordered_query2581 mixed_map109 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 38 31 35 76 2 14 4 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2852 ordered_query2112 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0396
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1757_1655 :
    rowColumnCheck integerGrams directData pair1757 1655 = true :=
  row_decoded_column integerGrams directData pair1757 pair1655 1655 pair_query1655.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1757 pair1655 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1757 pair1655 35 42 32 39 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1757.permutations
    pair_query1655.permutations (row_hnum_of_cached_queries integerGrams directData pair1757 pair1655 1757 1655 33 2 6 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1757
    pair_query1655 holo_map033 holo_dim2 holo_nums2 entry_holo2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 32 39 42 204 2 13 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2377 ordered_query2655 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0369 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    39 32 42 237 4 2 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2384 ordered_query2186 mixed_map237 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 32 39 35 237 4 4 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2846
    ordered_query2648 mixed_map237 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 39 32 35 204 2 14 4 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2853 ordered_query2179 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0396
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1757_1690 :
    rowColumnCheck integerGrams directData pair1757 1690 = true :=
  row_decoded_column integerGrams directData pair1757 pair1690 1690 pair_query1690.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1757 pair1690 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1757 pair1690 35 42 33 40 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1757.permutations
    pair_query1690.permutations (row_hnum_of_cached_queries integerGrams directData pair1757 pair1690 1757 1690 33 2 6 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1757
    pair_query1690 holo_map033 holo_dim2 holo_nums2 entry_holo2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 33 40 42 196 2 13 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2378 ordered_query2722 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0369 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    40 33 42 229 4 2 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2385 ordered_query2253 mixed_map229 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 33 40 35 229 4 4 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2847
    ordered_query2715 mixed_map229 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 40 33 35 196 2 14 4 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2854 ordered_query2246 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0396
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1757_1724 :
    rowColumnCheck integerGrams directData pair1757 1724 = true :=
  row_decoded_column integerGrams directData pair1757 pair1724 1724 pair_query1724.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1757 pair1724 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1757 pair1724 35 42 34 41 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1757.permutations
    pair_query1724.permutations (row_hnum_of_cached_queries integerGrams directData pair1757 pair1724 1757 1724 33 2 6 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1757
    pair_query1724 holo_map033 holo_dim2 holo_nums2 entry_holo2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 34 41 42 64 1 26 37 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2379 ordered_query2789 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1077 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 41 34 42 97 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2386 ordered_query2320
    First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 34 41 35 97 3 9 10 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2848 ordered_query2782 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 41 34 35 64 1 27 36 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query2855 ordered_query2313 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1116 (by decide +kernel) )) scalar063_00)

theorem coefficient_1757_1757 :
    rowColumnCheck integerGrams directData pair1757 1757 = true :=
  row_decoded_column integerGrams directData pair1757 pair1757 1757 pair_query1757.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1757 pair1757 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1757
    pair1757 35 42 35 42 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1757.permutations pair_query1757.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1757 pair1757 1757 1757 33 2 6 6 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1757 pair_query1757 holo_map033
    holo_dim2 holo_nums2 entry_holo2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 35 42 42 0 0 35 42 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query2380 ordered_query2856 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2387 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 42
    35 42 33 2 6 6 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2387 ordered_query2387 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 35 42 35 33 2 15 15 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query2849 ordered_query2849 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0435 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 42 42 35 35 0 0 42 35 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2856 ordered_query2380 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2849 (by decide +kernel) )) scalar063_06)

theorem coefficient_1757_1789 :
    rowColumnCheck integerGrams directData pair1757 1789 = true :=
  row_decoded_column integerGrams directData pair1757 pair1789 1789 pair_query1789.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1757 pair1789 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1757 pair1789 35 42 36 43 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1757.permutations
    pair_query1789.permutations (row_hnum_of_cached_queries integerGrams directData pair1757 pair1789 1757 1789 33 2 6 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1757
    pair_query1789 holo_map033 holo_dim2 holo_nums2 entry_holo2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 36 43 42 4 1 26 37 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query2381 ordered_query2923 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    43 36 42 37 3 3 4 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2388 ordered_query2454 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 36 43 35 37 3 9 10 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885)
    IntegerQuarticData.mixed3 ordered_query2850 ordered_query2916 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 42 43 36 35 4 1 27 36 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2857 ordered_query2447 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1116 (by decide +kernel) )) scalar063_00)

theorem coefficient_1757_2087 :
    rowColumnCheck integerGrams directData pair1757 2087 = true :=
  row_decoded_column integerGrams directData pair1757 pair2087 2087 pair_query2087.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1757 pair2087 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1757 pair2087 35 42 47 66 0 0 0 0 0 pair_query1757.permutations pair_query2087.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1757 pair2087 1757 2087 33 2 6 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1757 pair_query2087 holo_map033 holo_dim2 holo_nums2 entry_holo2_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    47 66 42 117 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2392 ordered_query4464 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 35 66 47 42 84 2 7 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2411 ordered_query3191 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0216 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 47 66 35 84 2 25 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2861 ordered_query4457
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0716 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 66 47 35 117 3 14 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2880 ordered_query3184 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_1757_2198 :
    rowColumnCheck integerGrams directData pair1757 2198 = true :=
  row_decoded_column integerGrams directData pair1757 pair2198 2198 pair_query2198.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1757 pair2198 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1757 pair2198 35 42 54 65 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1757.permutations
    pair_query2198.permutations (row_hnum_of_cached_queries integerGrams directData pair1757 pair2198 1757 2198 33 2 6 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1757
    pair_query2198 holo_map033 holo_dim2 holo_nums2 entry_holo2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 54 65 42 119 3 6 17 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2399 ordered_query4397 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 65 54 42 86 3 6 15 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2410 ordered_query3660
    First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 54 65 35 86 3 16 12 18 (-1) 1
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2868 ordered_query4390 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 65 54 35 119 3 14 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
    ordered_query2879 ordered_query3653 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) )) scalar063_02)

theorem coefficient_1757_2209 :
    rowColumnCheck integerGrams directData pair1757 2209 = true :=
  row_decoded_column integerGrams directData pair1757 pair2209 2209 pair_query2209.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1757 pair2209 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1757
    pair2209 35 42 55 64 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1757.permutations pair_query2209.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1757 pair2209 1757 2209 33 2 6 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1757 pair_query2209 holo_map033
    holo_dim2 holo_nums2 entry_holo2_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 55 64 42 87 3 6 17 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query2400 ordered_query4330 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 64 55 42 118 3 6 15 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2409 ordered_query3727 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 55 64 35 118 3 16 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2869
    ordered_query4323 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 64 55 35 87 3 14 12
    18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2878 ordered_query3720 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1757_2213 :
    rowColumnCheck integerGrams directData pair1757 2213 = true :=
  row_decoded_column integerGrams directData pair1757 pair2213 2213 pair_query2213.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1757 pair2213 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1757 pair2213 35 42 56 57 0 0 0 0 0 pair_query1757.permutations pair_query2213.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1757 pair2213 1757 2213 33 2 6 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1757 pair_query2213 holo_map033 holo_dim2 holo_nums2 entry_holo2_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    56 57 42 85 2 7 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2401 ordered_query3861 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0220 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 57 56 42 116 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2402 ordered_query3794 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 56 57 35 116 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2870 ordered_query3854
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 57 56 35 85 2 21 16 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2871 ordered_query3787 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0604 (by decide +kernel) )) scalar065_10)

theorem coefficient_1758_0304 :
    rowColumnCheck integerGrams directData pair1758 304 = true :=
  row_decoded_column integerGrams directData pair1758 pair0304 304 pair_query0304.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1758 pair0304 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1758 pair0304 35 43 4 46 0 0 0 0 0 pair_query1758.permutations pair_query0304.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1758 pair0304 1758 304 37 3 3 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1758 pair_query0304 holo_map037 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 4 46
    43 96 2 18 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2349 ordered_query3125 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0518 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 46 4 43 69 2 7 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2391 ordered_query0311 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0204 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 4 46 35 69 2 19 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2885 ordered_query3117 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0548 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 46 4 35 96 2 5 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2927 ordered_query0303
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0149 (by decide +kernel) )) scalar065_10)

theorem coefficient_1758_1175 :
    rowColumnCheck integerGrams directData pair1758 1175 = true :=
  row_decoded_column integerGrams directData pair1758 pair1175 1175 pair_query1175.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1758 pair1175 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1758
    pair1175 35 43 20 45 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1758.permutations pair_query1175.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1758 pair1175 1758 1175 37 3 3 6 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1758 pair_query1175 holo_map037
    holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 20 45 43 98 2 26 14 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query2365 ordered_query3058 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0742 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 45 20 43 71 3 6 3 18 1
    (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2390 ordered_query1383 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0111
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 20 45 35 71 3 10 12 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2901 ordered_query3050
    mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 45 20 35 98 2 5 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2926 ordered_query1375 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0163 (by decide +kernel) )) scalar056_06)

theorem coefficient_1758_1475 :
    rowColumnCheck integerGrams directData pair1758 1475 = true :=
  row_decoded_column integerGrams directData pair1758 pair1475 1475 pair_query1475.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1758 pair1475 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1758 pair1475 35 43 27 44 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1758.permutations
    pair_query1475.permutations (row_hnum_of_cached_queries integerGrams directData pair1758 pair1475 1758 1475 37 3 3 5 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1758
    pair_query1475 holo_map037 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 27 44 43 66 2 26 14 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2372 ordered_query2991 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0742 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    44 27 43 103 3 6 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2389 ordered_query1852 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 27 44 35 103 3 10 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2908 ordered_query2983 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    44 27 35 66 2 5 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2925 ordered_query1844 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0163 (by decide +kernel) )) scalar056_02)

theorem coefficient_1758_1586 :
    rowColumnCheck integerGrams directData pair1758 1586 = true :=
  row_decoded_column integerGrams directData pair1758 pair1586 1586 pair_query1586.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1758 pair1586 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1758 pair1586 35 43 30 41 0 0 0 0 0 pair_query1758.permutations pair_query1586.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1758 pair1586 1758 1586 37 3 3 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1758 pair_query1586 holo_map037 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 30
    41 43 68 1 16 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2375 ordered_query2790 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0667 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 41 30 43 97 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2386 ordered_query2053 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 30 41 35 97 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2911 ordered_query2782
    First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 41 30 35 68 1 37 6 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2922 ordered_query2045 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1486 (by decide +kernel) )) scalar065_10)

theorem coefficient_1758_1720 :
    rowColumnCheck integerGrams directData pair1758 1720 = true :=
  row_decoded_column integerGrams directData pair1758 pair1720 1720 pair_query1720.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1758 pair1720 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1758 pair1720 35 43 34 37 0 0 0 0 0 pair_query1758.permutations pair_query1720.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1758 pair1720 1758 1720 37 3 3 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1758 pair_query1720 holo_map037 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 34
    37 43 64 1 26 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2379 ordered_query2522 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1047 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 37 34 43 101 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2382 ordered_query2321 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 34 37 35 101 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2915 ordered_query2514
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 37 34 35 64 1 17 36 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query2918 ordered_query2313 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0716 (by decide +kernel) )) scalar065_10)

theorem coefficient_1758_1758 :
    rowColumnCheck integerGrams directData pair1758 1758 = true :=
  row_decoded_column integerGrams directData pair1758 pair1758 1758 pair_query1758.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1758 pair1758 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1758
    pair1758 35 43 35 43 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1758.permutations pair_query1758.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1758 pair1758 1758 1758 37 3 3 3 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1758 pair_query1758 holo_map037
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 35 43 43 0 0 35 43 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2380 ordered_query2924 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2388 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 43
    35 43 37 3 3 3 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2388 ordered_query2388 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 35 43 35 37 3 10 10 18 1 1 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query2916 ordered_query2916 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 43 43 35 35 0 0 43 35 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2924 ordered_query2380 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2916 (by decide +kernel) )) scalar056_13)

theorem coefficient_1758_1788 :
    rowColumnCheck integerGrams directData pair1758 1788 = true :=
  row_decoded_column integerGrams directData pair1758 pair1788 1788 pair_query1788.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1758 pair1788 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1758
    pair1788 35 43 36 42 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1758.permutations pair_query1788.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1758 pair1788 1758 1788 37 3 3 4 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1758 pair_query1788 holo_map037
    holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 36 42 43 4 1 26 27 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query2381 ordered_query2857 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 42 36 43 33 2 6 7 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2387 ordered_query2455 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 36 42 35 33 2 16 15 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2917
    ordered_query2849 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0463 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 42 36 35 4 1 37 36 40
    1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2923 ordered_query2447 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1516
    (by decide +kernel) )) scalar036_01)

theorem coefficient_1758_2157 :
    rowColumnCheck integerGrams directData pair1758 2157 = true :=
  row_decoded_column integerGrams directData pair1758 pair2157 2157 pair_query2157.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1758 pair2157 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1758 pair2157 35 43 51 66 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1758.permutations
    pair_query2157.permutations (row_hnum_of_cached_queries integerGrams directData pair1758 pair2157 1758 2157 37 3 3 7 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1758
    pair_query2157 holo_map037 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 51 66 43 113 3 3 17 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2396 ordered_query4465 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 66 51 43 84 2 7 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2411 ordered_query3460
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 51 66 35 84 2 27 16 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2932 ordered_query4457 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0772 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 66 51 35 113 3 14 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
    ordered_query2947 ordered_query3452 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) )) scalar056_01)

theorem coefficient_1758_2217 :
    rowColumnCheck integerGrams directData pair1758 2217 = true :=
  row_decoded_column integerGrams directData pair1758 pair2217 2217 pair_query2217.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1758 pair2217 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1758
    pair2217 35 43 56 61 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1758.permutations pair_query2217.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1758 pair2217 1758 2217 37 3 3 8 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1758 pair_query2217 holo_map037
    holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 56 61 43 85 2 7 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query2401 ordered_query4130 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0222 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 61 56 43 112 3 3 15 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2406 ordered_query3795 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 56 61 35 112 3 16 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2937
    ordered_query4122 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 61 56 35 85 2 23 16
    28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2942 ordered_query3787 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0660
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1759_0545 :
    rowColumnCheck integerGrams directData pair1759 545 = true :=
  row_decoded_column integerGrams directData pair1759 pair0545 545 pair_query0545.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1759 pair0545 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1759 pair0545 35 44 8 45 0 0 0 0 0 pair_query1759.permutations pair_query0545.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1759 pair0545 1759 545 103 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1759 pair_query0545 holo_map103 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    8 45 44 32 1 15 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2353 ordered_query3059 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0627 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 45 8 44 71 3 6 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2390 ordered_query0580 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 8 45 35 71 3 11 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2956 ordered_query3050 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 45 8 35 32 1 37 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2993 ordered_query0571
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1485 (by decide +kernel) )) scalar065_10)

theorem coefficient_1759_1222 :
    rowColumnCheck integerGrams directData pair1759 1222 = true :=
  row_decoded_column integerGrams directData pair1759 pair1222 1222 pair_query1222.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1759 pair1222 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1759
    pair1222 35 44 21 46 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1759.permutations pair_query1222.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1759 pair1222 1759 1222 103 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1759 pair_query1222
    holo_map103 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 21 46 44 34 1 35 37 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query2366 ordered_query3126 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1437 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 46 21 44 69 2 7 5 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2391 ordered_query1451 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 21 46 35 69 2 14 16 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2969 ordered_query3117 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0408 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44
    46 21 35 34 1 27 25 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2994 ordered_query1442 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1105 (by decide +kernel) )) scalar036_01)

theorem coefficient_1759_1307 :
    rowColumnCheck integerGrams directData pair1759 1307 = true :=
  row_decoded_column integerGrams directData pair1759 pair1307 1307 pair_query1307.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1759 pair1307 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1759 pair1307 35 44 23 42 0 0 0 0 0 pair_query1759.permutations pair_query1307.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1759 pair1307 1759 1307 103 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1759 pair_query1307 holo_map103 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    23 42 44 70 2 25 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2368 ordered_query2858 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0705 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 42 23 44 33 2 6 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2387 ordered_query1585 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 23 42 35 33 2 19 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2971 ordered_query2849
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0547 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 42 23 35 70 2 14 20 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2990 ordered_query1576 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0412 (by decide +kernel) )) scalar065_10)

theorem coefficient_1759_1474 :
    rowColumnCheck integerGrams directData pair1759 1474 = true :=
  row_decoded_column integerGrams directData pair1759 pair1474 1474 pair_query1474.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1759 pair1474 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1759 pair1474 35 44 27 43 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1759.permutations
    pair_query1474.permutations (row_hnum_of_cached_queries integerGrams directData pair1759 pair1474 1759 1474 103 3 6 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1759
    pair_query1474 holo_map103 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 27 43 44 66 2 26 5 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2372 ordered_query2925 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0733 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    43 27 44 37 3 3 5 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2388 ordered_query1853 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 27 43 35 37 3 13 10 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2975 ordered_query2916 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 44 43 27 35 66 2 14 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2991 ordered_query1844 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0415 (by decide +kernel) )) scalar056_02)

theorem coefficient_1759_1507 :
    rowColumnCheck integerGrams directData pair1759 1507 = true :=
  row_decoded_column integerGrams directData pair1759 pair1507 1507 pair_query1507.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1759 pair1507 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1759 pair1507 35 44 28 37 0 0 0 0 0 pair_query1759.permutations pair_query1507.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1759 pair1507 1759 1507 103 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1759 pair_query1507 holo_map103 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    28 37 44 2 1 35 7 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2373 ordered_query2523 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1407 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 37 28 44 101 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2382 ordered_query1920 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 28 37 35 101 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2976 ordered_query2514
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 37 28 35 2 1 17 25 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2985 ordered_query1911 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0705 (by decide +kernel) )) scalar065_10)

theorem coefficient_1759_1549 :
    rowColumnCheck integerGrams directData pair1759 1549 = true :=
  row_decoded_column integerGrams directData pair1759 pair1549 1549 pair_query1549.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1759 pair1549 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1759
    pair1549 35 44 29 41 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1759.permutations pair_query1549.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1759 pair1549 1759 1549 103 3 6 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1759 pair_query1549
    holo_map103 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 29 41 44 6 2 26 5 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query2374 ordered_query2791 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0733 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 41 29 44 97 3 3 5 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2386 ordered_query1987 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 29 41 35 97 3 13 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2977
    ordered_query2782 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 41 29 35 6 2 14 23 28
    1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2989 ordered_query1978 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0415
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1759_1759 :
    rowColumnCheck integerGrams directData pair1759 1759 = true :=
  row_decoded_column integerGrams directData pair1759 pair1759 1759 pair_query1759.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1759 pair1759 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1759
    pair1759 35 44 35 44 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1759.permutations pair_query1759.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1759 pair1759 1759 1759 103 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1759 pair_query1759 holo_map103
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 35 44 44 0 0 35 44 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2380 ordered_query2992 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2389 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 44
    35 44 103 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2389 ordered_query2389 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 35 44 35 103 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2983
    ordered_query2983 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 44 35 35 0 0 44 35 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2992 ordered_query2380 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2983 (by decide +kernel) )) scalar056_13)

theorem coefficient_1759_2171 :
    rowColumnCheck integerGrams directData pair1759 2171 = true :=
  row_decoded_column integerGrams directData pair1759 pair2171 2171 pair_query2171.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1759 pair2171 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1759
    pair2171 35 44 52 65 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1759.permutations pair_query2171.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1759 pair2171 1759 2171 103 3 6 7 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1759 pair_query2171 holo_map103
    holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 52 65 44 49 2 6 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query2397 ordered_query4399 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 65
    52 44 86 3 6 14 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2410 ordered_query3528 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 52 65 35 86 3 17 12 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query3000 ordered_query4390 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 44 65 52 35 49 2 23 15 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3013 ordered_query3519 First066Data.first066_mixed_map049
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0659 (by decide +kernel) )) scalar056_06)

theorem coefficient_1759_2207 :
    rowColumnCheck integerGrams directData pair1759 2207 = true :=
  row_decoded_column integerGrams directData pair1759 pair2207 2207 pair_query2207.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1759 pair2207 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1759 pair2207 35 44 55 62 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1759.permutations
    pair_query2207.permutations (row_hnum_of_cached_queries integerGrams directData pair1759 pair2207 1759 2207 103 3 6 8 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1759
    pair_query2207 holo_map103 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 55 62 44 87 3 6 16 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2400 ordered_query4198 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    62 55 44 48 2 6 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2407 ordered_query3729 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 55 62 35 48 2 27 15 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3003 ordered_query4189 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0771 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 44 62 55 35 87 3 15 12 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3010 ordered_query3720 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) )) scalar056_01)

theorem coefficient_1760_0544 :
    rowColumnCheck integerGrams directData pair1760 544 = true :=
  row_decoded_column integerGrams directData pair1760 pair0544 544 pair_query0544.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1760 pair0544 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1760 pair0544 35 45 8 44 0 0 0 0 0 pair_query1760.permutations pair_query0544.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1760 pair0544 1760 544 71 3 6 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1760 pair_query0544 holo_map071 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 8 44
    45 32 1 15 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2353 ordered_query2993 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0637 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 44 8 45 103 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2389 ordered_query0581 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 8 44 35 103 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3023 ordered_query2983 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 44 8 35 32 1 27 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3059 ordered_query0571
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1085 (by decide +kernel) )) scalar065_10)

theorem coefficient_1760_0978 :
    rowColumnCheck integerGrams directData pair1760 978 = true :=
  row_decoded_column integerGrams directData pair1760 pair0978 978 pair_query0978.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1760 pair0978 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1760 pair0978 35 45 16 42 0 0 0 0 0 pair_query1760.permutations pair_query0978.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1760 pair0978 1760 978 71 3 6 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1760 pair_query0978 holo_map071 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 16
    42 45 102 2 25 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2361 ordered_query2859 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0705 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 42 16 45 33 2 6 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2387 ordered_query1117 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 16 42 35 33 2 18 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3031 ordered_query2849
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0519 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 42 16 35 102 2 14 20 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3057 ordered_query1107 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0412 (by decide +kernel) )) scalar065_10)

theorem coefficient_1760_1173 :
    rowColumnCheck integerGrams directData pair1760 1173 = true :=
  row_decoded_column integerGrams directData pair1760 pair1173 1173 pair_query1173.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1760 pair1173 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1760
    pair1173 35 45 20 43 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1760.permutations pair_query1173.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1760 pair1173 1760 1173 71 3 6 3 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1760 pair_query1173 holo_map071
    holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 20 43 45 98 2 26 5 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query2365 ordered_query2926 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0733 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 43 20 45 37 3 3 6 18 1
    (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2388 ordered_query1385 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 20 43 35 37 3 12 10 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3035
    ordered_query2916 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 43 20 35 98 2 14 23
    28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3058 ordered_query1375 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0415
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1760_1213 :
    rowColumnCheck integerGrams directData pair1760 1213 = true :=
  row_decoded_column integerGrams directData pair1760 pair1213 1213 pair_query1213.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1760 pair1213 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1760 pair1213 35 45 21 37 0 0 0 0 0 pair_query1760.permutations pair_query1213.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1760 pair1213 1760 1213 71 3 6 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1760 pair_query1213 holo_map071 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 21
    37 45 34 1 35 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2366 ordered_query2524 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1407 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 37 21 45 101 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2382 ordered_query1452 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 21 37 35 101 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3036 ordered_query2514
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 37 21 35 34 1 17 25 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query3052 ordered_query1442 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0705 (by decide +kernel) )) scalar065_10)

theorem coefficient_1760_1262 :
    rowColumnCheck integerGrams directData pair1760 1262 = true :=
  row_decoded_column integerGrams directData pair1760 pair1262 1262 pair_query1262.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1760 pair1262 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1760 pair1262 35 45 22 41 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1760.permutations
    pair_query1262.permutations (row_hnum_of_cached_queries integerGrams directData pair1760 pair1262 1760 1262 71 3 6 4 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1760
    pair_query1262 holo_map071 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 22 41 45 38 2 26 5 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2367 ordered_query2792 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0733 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    41 22 45 97 3 3 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2386 ordered_query1519 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 22 41 35 97 3 12 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3037 ordered_query2782 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 45 41 22 35 38 2 14 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3056 ordered_query1509 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0415 (by decide +kernel) )) scalar056_02)

theorem coefficient_1760_1516 :
    rowColumnCheck integerGrams directData pair1760 1516 = true :=
  row_decoded_column integerGrams directData pair1760 pair1516 1516 pair_query1516.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1760 pair1516 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1760
    pair1516 35 45 28 46 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1760.permutations pair_query1516.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1760 pair1516 1760 1516 71 3 6 5 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1760 pair_query1516 holo_map071
    holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 28 46 45 2 1 35 37 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query2373 ordered_query3127 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1437 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 46
    28 45 69 2 7 6 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2391 ordered_query1921 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 28 46 35 69 2 15 16 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3043
    ordered_query3117 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0436 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 46 28 35 2 1 27 25 40 1 1
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3061 ordered_query1911 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1105 (by decide +kernel) )) scalar036_01)

theorem coefficient_1760_1760 :
    rowColumnCheck integerGrams directData pair1760 1760 = true :=
  row_decoded_column integerGrams directData pair1760 pair1760 1760 pair_query1760.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1760 pair1760 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1760
    pair1760 35 45 35 45 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1760.permutations pair_query1760.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1760 pair1760 1760 1760 71 3 6 6 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1760 pair_query1760 holo_map071
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 35 45 45 0 0 35 45 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2380 ordered_query3060 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2390 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 45
    35 45 71 3 6 6 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2390 ordered_query2390 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 35 45 35 71 3 12 12 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3050
    ordered_query3050 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 45 35 35 0 0 45 35 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3060 ordered_query2380 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3050 (by decide +kernel) )) scalar056_13)

theorem coefficient_1760_2170 :
    rowColumnCheck integerGrams directData pair1760 2170 = true :=
  row_decoded_column integerGrams directData pair1760 pair2170 2170 pair_query2170.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1760 pair2170 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1760 pair2170 35 45 52 64 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1760.permutations
    pair_query2170.permutations (row_hnum_of_cached_queries integerGrams directData pair1760 pair2170 1760 2170 71 3 6 7 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1760
    pair_query2170 holo_map071 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 52 64 45 49 2 6 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2397 ordered_query4333 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0195 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 64 52 45 118 3 6 14 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2409 ordered_query3529 First066Data.first066_mixed_map118
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 52 64 35 118 3 17 12 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3067 ordered_query4323 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 45 64 52 35 49 2 22 15 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3079 ordered_query3519
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0631 (by decide +kernel) )) scalar056_02)

theorem coefficient_1760_2195 :
    rowColumnCheck integerGrams directData pair1760 2195 = true :=
  row_decoded_column integerGrams directData pair1760 pair2195 2195 pair_query2195.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1760 pair2195 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1760
    pair2195 35 45 54 62 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1760.permutations pair_query2195.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1760 pair2195 1760 2195 71 3 6 8 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1760 pair_query2195 holo_map071
    holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 54 62 45 119 3 6 16 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query2399 ordered_query4199 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 62 54 45 48 2 6 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2407 ordered_query3663 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 54 62 35 48 2 26 15 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3069
    ordered_query4189 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0743 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 62 54 35 119 3 15 12
    18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3077 ordered_query3653 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1761_0042 :
    rowColumnCheck integerGrams directData pair1761 42 = true :=
  row_decoded_column integerGrams directData pair1761 pair0042 42 pair_query0042.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1761 pair0042 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1761 pair0042 35 46 0 42 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query1761.permutations
    pair_query0042.permutations (row_hnum_of_cached_queries integerGrams directData pair1761 pair0042 1761 42 69 2 7 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query1761
    pair_query0042 holo_map069 holo_dim2 holo_nums2 entry_holo2_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 0 42 46 100 2 17 5 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2345 ordered_query2860 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0481 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 42 0 46 33 2 6 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2387 ordered_query0046 First066Data.first066_mixed_map033
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 0 42 35 33 2 17 15 28 1 1 (-3077298693035345688689974194)
    (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query3082 ordered_query2849 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0491 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 42 0 35 100 2 14 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3124 ordered_query0035
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0392 (by decide +kernel) )) scalar063_04)

theorem coefficient_1761_0301 :
    rowColumnCheck integerGrams directData pair1761 301 = true :=
  row_decoded_column integerGrams directData pair1761 pair0301 301 pair_query0301.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1761 pair0301 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1761 pair0301 35 46 4 43 0 0 0 0 0 pair_query1761.permutations pair_query0301.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1761 pair0301 1761 301 69 2 7 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1761 pair_query0301 holo_map069 holo_dim2 holo_nums2 entry_holo2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    4 43 46 96 2 18 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2349 ordered_query2927 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0509 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 43 4 46 37 3 3 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2388 ordered_query0314 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 4 43 35 37 3 11 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3086 ordered_query2916
    First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 43 4 35 96 2 14 9 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3125 ordered_query0303 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0401 (by decide +kernel) )) scalar065_10)

theorem coefficient_1761_0537 :
    rowColumnCheck integerGrams directData pair1761 537 = true :=
  row_decoded_column integerGrams directData pair1761 pair0537 537 pair_query0537.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1761 pair0537 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1761 pair0537 35 46 8 37 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1761.permutations
    pair_query0537.permutations (row_hnum_of_cached_queries integerGrams directData pair1761 pair0537 1761 537 69 2 7 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1761
    pair_query0537 holo_map069 holo_dim2 holo_nums2 entry_holo2_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 8 37 46 32 1 15 7 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query2353 ordered_query2525 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0607 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 37 8 46 101 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2382 ordered_query0582 First066Data.first066_mixed_map101
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 8 37 35 101 3 11 7 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3090 ordered_query2514 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 37 8 35 32 1 17 5 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3119 ordered_query0571 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0685 (by decide +kernel) )) scalar063_03)

theorem coefficient_1761_0596 :
    rowColumnCheck integerGrams directData pair1761 596 = true :=
  row_decoded_column integerGrams directData pair1761 pair0596 596 pair_query0596.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1761 pair0596 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1761 pair0596 35 46 9 38 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1761.permutations
    pair_query0596.permutations (row_hnum_of_cached_queries integerGrams directData pair1761 pair0596 1761 596 69 2 7 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1761
    pair_query0596 holo_map069 holo_dim2 holo_nums2 entry_holo2_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 9 38 46 40 2 12 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2354 ordered_query2592 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0341 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 38 9 46 109 4 2 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2383 ordered_query0649 mixed_map109 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 9 38 35 109 4 5 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3091 ordered_query2581 mixed_map109 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    38 9 35 40 2 14 3 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3120 ordered_query0638 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0395 (by decide +kernel) )) scalar063_05)

theorem coefficient_1761_0654 :
    rowColumnCheck integerGrams directData pair1761 654 = true :=
  row_decoded_column integerGrams directData pair1761 pair0654 654 pair_query0654.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1761 pair0654 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1761 pair0654 35 46 10 39 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1761.permutations
    pair_query0654.permutations (row_hnum_of_cached_queries integerGrams directData pair1761 pair0654 1761 654 69 2 7 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1761
    pair_query0654 holo_map069 holo_dim2 holo_nums2 entry_holo2_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 10 39 46 168 2 12 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2355 ordered_query2659 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0341 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 39 10 46 237 4 2 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2384 ordered_query0716 mixed_map237 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 10 39 35 237 4 5 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3092 ordered_query2648 mixed_map237 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    39 10 35 168 2 14 3 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3121 ordered_query0705 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0395 (by decide +kernel) )) scalar063_05)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
