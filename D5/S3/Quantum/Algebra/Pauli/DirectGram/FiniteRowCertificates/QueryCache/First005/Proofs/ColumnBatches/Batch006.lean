/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/ColumnBatches/Batch006
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/ColumnBatches/Batch006.coefficient_0355_0355
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Entries005Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Entries005Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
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

theorem coefficient_0355_0355 :
    rowColumnCheck integerGrams directData pair0355 355 = true :=
  row_decoded_column integerGrams directData pair0355 pair0355 355 pair_query0355.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0355 pair0355 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0355
    pair0355 5 35 5 35 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0355.permutations pair_query0355.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0355 pair0355 355 355 104 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0355 pair_query0355 holo_map104
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 35 35 0 0 5 35 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0340 ordered_query2380 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0370 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 35 5
    35 104 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0370 ordered_query0370 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 5 35 5 104 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2350
    ordered_query2350 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 35 5 5 0 0 35 5 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2380 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2350 (by decide +kernel) )) scalar056_13)

theorem coefficient_0355_0592 :
    rowColumnCheck integerGrams directData pair0355 592 = true :=
  row_decoded_column integerGrams directData pair0355 pair0592 592 pair_query0592.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0355 pair0592 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0355
    pair0592 5 35 9 34 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0355.permutations pair_query0592.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0355 pair0592 355 592 104 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0355 pair_query0592
    holo_map104 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 9 34 35 64 1 31 36 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0344 ordered_query2313 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    34 9 35 40 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0369 ordered_query0638 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 9 34 5 40 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2354 ordered_query2283 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 34 9 5 64 1 26 21 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2379 ordered_query0608 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1061 (by decide +kernel) )) scalar036_01)

theorem coefficient_0355_0757 :
    rowColumnCheck integerGrams directData pair0355 757 = true :=
  row_decoded_column integerGrams directData pair0355 pair0757 757 pair_query0757.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0355 pair0757 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0355 pair0757 5 35 12 31 0 0 0 0 0 pair_query0355.permutations pair_query0757.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0355 pair0757 355 757 104 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0355 pair_query0757 holo_map104 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 12
    31 35 76 2 21 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0347 ordered_query2112 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0592 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 31 12 35 36 2 2 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0366 ordered_query0839 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 12 31 5 36 2 18 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2357 ordered_query2082
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 31 12 5 76 2 13 24 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2376 ordered_query0809 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0388 (by decide +kernel) )) scalar065_10)

theorem coefficient_0355_0810 :
    rowColumnCheck integerGrams directData pair0355 810 = true :=
  row_decoded_column integerGrams directData pair0355 pair0810 810 pair_query0810.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0355 pair0810 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0355 pair0810 5 35 13 30 0 0 0 0 0 pair_query0355.permutations pair_query0810.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0355 pair0810 355 810 104 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0355 pair_query0810 holo_map104 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 13
    30 35 68 1 21 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0348 ordered_query2045 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0846 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 30 13 35 44 3 2 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0365 ordered_query0906 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 13 30 5 44 3 12 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2358 ordered_query2015 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 30 13 5 68 1 16 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2375 ordered_query0876 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0671 (by decide +kernel) )) scalar065_10)

theorem coefficient_0355_0866 :
    rowColumnCheck integerGrams directData pair0355 866 = true :=
  row_decoded_column integerGrams directData pair0355 pair0866 866 pair_query0866.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0355 pair0866 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0355
    pair0866 5 35 14 33 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0355.permutations pair_query0866.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0355 pair0866 355 866 104 3 6 3 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0355 pair_query0866 holo_map104
    holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 14 33 35 196 2 23 4 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0349 ordered_query2246 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0648 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 33 14 35 172 3 3 6 18 (-1)
    1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0368 ordered_query0973 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0060
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 14 33 5 172 3 12 10 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2359 ordered_query2216
    mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 33 14 5 196 2 13 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2378 ordered_query0943 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0390 (by decide +kernel) )) scalar056_06)

theorem coefficient_0355_0917 :
    rowColumnCheck integerGrams directData pair0355 917 = true :=
  row_decoded_column integerGrams directData pair0355 pair0917 917 pair_query0917.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0355 pair0917 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0355 pair0917 5 35 15 32 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0355.permutations
    pair_query0917.permutations (row_hnum_of_cached_queries integerGrams directData pair0355 pair0917 355 917 104 3 6 4 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0355
    pair_query0917 holo_map104 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 15 32 35 204 2 22 4 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0350 ordered_query2179 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0620 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    32 15 35 164 3 4 6 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0367 ordered_query1040 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 15 32 5 164 3 12 9 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2360
    ordered_query2149 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 32 15 5 204 2 13 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2377 ordered_query1010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0391
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0355_1015 :
    rowColumnCheck integerGrams directData pair0355 1015 = true :=
  row_decoded_column integerGrams directData pair0355 pair1015 1015 pair_query1015.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0355 pair1015 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0355
    pair1015 5 35 17 29 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0355.permutations pair_query1015.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0355 pair1015 355 1015 104 3 6 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0355 pair_query1015
    holo_map104 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 17 29 35 6 2 2 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0352 ordered_query1978 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 29 17 35 110 3 5 14 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0364 ordered_query1174 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 17 29 5 110 3 17 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2362 ordered_query1948
    mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 29 17 5 6 2 26 11 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2374 ordered_query1144 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0739 (by decide +kernel) )) scalar056_06)

theorem coefficient_0355_1245 :
    rowColumnCheck integerGrams directData pair0355 1245 = true :=
  row_decoded_column integerGrams directData pair0355 pair1245 1245 pair_query1245.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0355 pair1245 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0355 pair1245 5 35 22 24 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0355.permutations
    pair_query1245.permutations (row_hnum_of_cached_queries integerGrams directData pair0355 pair1245 355 1245 104 3 6 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0355
    pair_query1245 holo_map104 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 22 24 35 78 3 5 14 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0357 ordered_query1643 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    24 22 35 38 2 2 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0359 ordered_query1509 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 22 24 5 38 2 26 11 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2367
    ordered_query1613 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0739 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 24 22 5 78 3 17 13 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2369 ordered_query1479 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319
    (by decide +kernel) )) scalar056_01)

theorem coefficient_0356_0101 :
    rowColumnCheck integerGrams directData pair0356 101 = true :=
  row_decoded_column integerGrams directData pair0356 pair0101 101 pair_query0101.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0356 pair0101 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0356 pair0101 5 36 1 35 0 0 0 0 0 pair_query0356.permutations pair_query0101.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0356 pair0101 356 101 108 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0356 pair_query0101 holo_map108 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1
    35 36 4 1 11 26 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0336 ordered_query2381 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0466 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 35 1 36 104 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0370 ordered_query0103 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0108
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 1 35 5 104 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2413 ordered_query2350 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 35 1 5 4 1 36 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2447 ordered_query0072 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1441 (by decide +kernel) )) scalar065_10)

theorem coefficient_0356_0356 :
    rowColumnCheck integerGrams directData pair0356 356 = true :=
  row_decoded_column integerGrams directData pair0356 pair0356 356 pair_query0356.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0356 pair0356 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0356
    pair0356 5 36 5 36 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0356.permutations pair_query0356.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0356 pair0356 356 356 108 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0356 pair_query0356 holo_map108
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 36 36 0 0 5 36 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0340 ordered_query2448 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0371 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 36 5
    36 108 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0371 ordered_query0371 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 5 36 5 108 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2417
    ordered_query2417 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 36 5 5 0 0 36 5 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2448 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2417 (by decide +kernel) )) scalar056_13)

theorem coefficient_0356_0531 :
    rowColumnCheck integerGrams directData pair0356 531 = true :=
  row_decoded_column integerGrams directData pair0356 pair0531 531 pair_query0531.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0356 pair0531 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0356 pair0531 5 36 8 31 0 0 0 0 0 pair_query0356.permutations pair_query0531.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0356 pair0531 356 531 108 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0356 pair_query0531 holo_map108 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 8
    31 36 72 2 25 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0343 ordered_query2113 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0704 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 31 8 36 36 2 2 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0366 ordered_query0572 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 8 31 5 36 2 19 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2420 ordered_query2082
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 31 8 5 72 2 13 20 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2443 ordered_query0541 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0384 (by decide +kernel) )) scalar065_10)

theorem coefficient_0356_0588 :
    rowColumnCheck integerGrams directData pair0356 588 = true :=
  row_decoded_column integerGrams directData pair0356 pair0588 588 pair_query0588.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0356 pair0588 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0356 pair0588 5 36 9 30 0 0 0 0 0 pair_query0356.permutations pair_query0588.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0356 pair0588 356 588 108 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0356 pair_query0588 holo_map108 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 9
    30 36 64 1 31 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0344 ordered_query2046 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 30 9 36 44 3 2 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0365 ordered_query0639 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 9 30 5 44 3 13 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2421 ordered_query2015 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 30 9 5 64 1 16 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2442 ordered_query0608 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0661 (by decide +kernel) )) scalar065_10)

theorem coefficient_0356_0648 :
    rowColumnCheck integerGrams directData pair0356 648 = true :=
  row_decoded_column integerGrams directData pair0356 pair0648 648 pair_query0648.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0356 pair0648 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0356 pair0648 5 36 10 33 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0356.permutations
    pair_query0648.permutations (row_hnum_of_cached_queries integerGrams directData pair0356 pair0648 356 648 108 3 5 3 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0356
    pair_query0648 holo_map108 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 10 33 36 192 2 27 4 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0345 ordered_query2247 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0760 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    33 10 36 172 3 3 5 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0368 ordered_query0706 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 10 33 5 172 3 13 10 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2422
    ordered_query2216 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 33 10 5 192 2 13 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2445 ordered_query0675 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0386
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0356_0703 :
    rowColumnCheck integerGrams directData pair0356 703 = true :=
  row_decoded_column integerGrams directData pair0356 pair0703 703 pair_query0703.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0356 pair0703 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0356
    pair0703 5 36 11 32 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0356.permutations pair_query0703.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0356 pair0703 356 703 108 3 5 4 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0356 pair_query0703 holo_map108
    holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 11 32 36 200 2 26 4 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0346 ordered_query2180 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0732 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 32 11 36 164 3 4 5 18 (-1)
    1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0367 ordered_query0773 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0077
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 11 32 5 164 3 13 9 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2423 ordered_query2149
    mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 32 11 5 200 2 13 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2444 ordered_query0742 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0387 (by decide +kernel) )) scalar056_06)

theorem coefficient_0356_0814 :
    rowColumnCheck integerGrams directData pair0356 814 = true :=
  row_decoded_column integerGrams directData pair0356 pair0814 814 pair_query0814.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0356 pair0814 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0356
    pair0814 5 36 13 34 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0356.permutations pair_query0814.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0356 pair0814 356 814 108 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0356 pair_query0814
    holo_map108 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 13 34 36 68 1 21 26 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0348 ordered_query2314 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0866 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    34 13 36 40 2 2 4 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0369 ordered_query0907 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 13 34 5 40 2 13 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2425 ordered_query2283 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0375 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 36 34 13 5 68 1 36 31 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2446 ordered_query0876 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1471 (by decide +kernel) )) scalar036_01)

theorem coefficient_0356_1014 :
    rowColumnCheck integerGrams directData pair0356 1014 = true :=
  row_decoded_column integerGrams directData pair0356 pair1014 1014 pair_query1014.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0356 pair1014 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0356 pair1014 5 36 17 28 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0356.permutations
    pair_query1014.permutations (row_hnum_of_cached_queries integerGrams directData pair0356 pair1014 356 1014 108 3 5 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0356
    pair_query1014 holo_map108 holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 17 28 36 6 2 2 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0352 ordered_query1912 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    28 17 36 106 3 6 14 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0363 ordered_query1175 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 17 28 5 106 3 17 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2429 ordered_query1881 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36
    28 17 5 6 2 27 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2440 ordered_query1144 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0767 (by decide +kernel) )) scalar056_02)

theorem coefficient_0356_1200 :
    rowColumnCheck integerGrams directData pair0356 1200 = true :=
  row_decoded_column integerGrams directData pair0356 pair1200 1200 pair_query1200.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0356 pair1200 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0356
    pair1200 5 36 21 24 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0356.permutations pair_query1200.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0356 pair1200 356 1200 108 3 5 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0356 pair_query1200
    holo_map108 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 21 24 36 74 3 6 14 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0356 ordered_query1644 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    24 21 36 38 2 2 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0359 ordered_query1443 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 21 24 5 38 2 27 11 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2433
    ordered_query1613 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 24 21 5 74 3 17 12 18 1 (-1)
    (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2436 ordered_query1412 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0357_0107 :
    rowColumnCheck integerGrams directData pair0357 107 = true :=
  row_decoded_column integerGrams directData pair0357 pair0107 107 pair_query0107.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0357 pair0107 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0357
    pair0107 5 37 1 41 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0357.permutations pair_query0107.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0357 pair0107 357 107 13 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0357 pair_query0107 holo_map013
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1 41 37 4 1 11 17 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0336 ordered_query2784 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0457 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 41 1 37 9 2 2 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0376 ordered_query0104 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0057 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 37 1 41 5 9 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2480 ordered_query2752 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 41 1 5 4 1 7 1 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2520 ordered_query0072 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0281 (by decide +kernel) )) scalar036_02)

theorem coefficient_0357_0296 :
    rowColumnCheck integerGrams directData pair0357 296 = true :=
  row_decoded_column integerGrams directData pair0357 pair0296 296 pair_query0296.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0357 pair0296 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0357
    pair0296 5 37 4 38 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0357.permutations pair_query0296.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0357 pair0296 357 296 13 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0357 pair_query0296 holo_map013
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 4 38 37 8 1 11 17 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0339 ordered_query2583 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0457 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 38 4 37 5 2 2 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0373 ordered_query0305 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0057 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 37 4 38 5 5 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2483 ordered_query2551 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 38 4 5 8 1 7 1 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2517 ordered_query0273 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0281 (by decide +kernel) )) scalar036_02)

theorem coefficient_0357_0357 :
    rowColumnCheck integerGrams directData pair0357 357 = true :=
  row_decoded_column integerGrams directData pair0357 pair0357 357 pair_query0357.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0357 pair0357 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0357 pair0357 5 37 5 37 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0357.permutations
    pair_query0357.permutations (row_hnum_of_cached_queries integerGrams directData pair0357 pair0357 357 357 13 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0357
    pair_query0357 holo_map013 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 37 37 0 0 5 37 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0340 ordered_query2516 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0372 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 37 5 37 13 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0372 ordered_query0372 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 5 37 5 13 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query2484 ordered_query2484 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    37 5 5 0 0 37 5 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2516 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2484 (by decide +kernel) )) scalar036_03)

theorem coefficient_0357_0421 :
    rowColumnCheck integerGrams directData pair0357 421 = true :=
  row_decoded_column integerGrams directData pair0357 pair0421 421 pair_query0421.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0357 pair0421 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0357 pair0421 5 37 6 40 0 0 0 0 0 pair_query0357.permutations pair_query0421.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0357 pair0421 357 421 13 3 2 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0357 pair_query0421 holo_map013 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 6 40
    37 128 1 31 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0341 ordered_query2717 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1257 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 40 6 37 141 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0375 ordered_query0439 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 6 40 5 141 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2485 ordered_query2685 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 40 6 5 128 1 7 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2519 ordered_query0407 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0301 (by decide +kernel) )) scalar065_10)

theorem coefficient_0357_0480 :
    rowColumnCheck integerGrams directData pair0357 480 = true :=
  row_decoded_column integerGrams directData pair0357 pair0480 480 pair_query0480.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0357 pair0480 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0357 pair0480 5 37 7 39 0 0 0 0 0 pair_query0357.permutations pair_query0480.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0357 pair0480 357 480 13 3 2 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0357 pair_query0480 holo_map013 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 7 39
    37 136 1 21 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0342 ordered_query2650 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0857 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 39 7 37 133 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0374 ordered_query0506 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 7 39 5 133 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2486 ordered_query2618 mixed_map133 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 39 7 5 136 1 7 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2518 ordered_query0474 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0311 (by decide +kernel) )) scalar065_10)

theorem coefficient_0357_0601 :
    rowColumnCheck integerGrams directData pair0357 601 = true :=
  row_decoded_column integerGrams directData pair0357 pair0601 601 pair_query0601.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0357 pair0601 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0357 pair0601 5 37 9 43 0 0 0 0 0 pair_query0357.permutations pair_query0601.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0357 pair0601 357 601 13 3 2 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0357 pair_query0601 holo_map013 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 9 43
    37 64 1 31 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0344 ordered_query2918 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1257 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 43 9 37 77 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0378 ordered_query0640 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 9 43 5 77 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2488 ordered_query2886 mixed_map077 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 43 9 5 64 1 7 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2522 ordered_query0608 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0301 (by decide +kernel) )) scalar065_10)

theorem coefficient_0357_0822 :
    rowColumnCheck integerGrams directData pair0357 822 = true :=
  row_decoded_column integerGrams directData pair0357 pair0822 822 pair_query0822.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0357 pair0822 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0357 pair0822 5 37 13 42 0 0 0 0 0 pair_query0357.permutations pair_query0822.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0357 pair0822 357 822 13 3 2 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0357 pair_query0822 holo_map013 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 13 42
    37 68 1 21 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0348 ordered_query2851 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0857 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 42 13 37 73 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0377 ordered_query0908 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 13 42 5 73 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2492 ordered_query2819 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 42 13 5 68 1 7 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2521 ordered_query0876 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0311 (by decide +kernel) )) scalar065_10)

theorem coefficient_0357_2101 :
    rowColumnCheck integerGrams directData pair0357 2101 = true :=
  row_decoded_column integerGrams directData pair0357 pair2101 2101 pair_query2101.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0357 pair2101 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0357 pair2101 5 37 48 61 0 0 0 0 0 pair_query0357.permutations pair_query2101.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0357 pair2101 357 2101 13 3 2 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0357 pair_query2101 holo_map013 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 48 61
    37 21 2 2 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0383 ordered_query4124 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0081 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 61 48 37 24 2 2 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0396 ordered_query3253 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 48 61 5 24 2 24 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2527 ordered_query4092 First066Data.first066_mixed_map024
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 61 48 5 21 2 20 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2
    ordered_query2540 ordered_query3221 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) )) scalar065_10)

theorem coefficient_0357_2149 :
    rowColumnCheck integerGrams directData pair0357 2149 = true :=
  row_decoded_column integerGrams directData pair0357 pair2149 2149 pair_query2149.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0357 pair2149 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0357 pair2149 5 37 51 58 0 0 0 0 0 pair_query0357.permutations pair_query2149.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0357 pair2149 357 2149 13 3 2 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0357 pair_query2149 holo_map013 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 51 58
    37 25 2 2 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0386 ordered_query3923 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0081 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 58 51 37 20 2 2 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0393 ordered_query3454 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 51 58 5 20 2 24 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2530 ordered_query3891 First066Data.first066_mixed_map020
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 58 51 5 25 2 20 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2
    ordered_query2537 ordered_query3422 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) )) scalar065_10)

theorem coefficient_0358_0041 :
    rowColumnCheck integerGrams directData pair0358 41 = true :=
  row_decoded_column integerGrams directData pair0358 pair0041 41 pair_query0041.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0358 pair0041 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0358 pair0041 5 38 0 41 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0358.permutations
    pair_query0041.permutations (row_hnum_of_cached_queries integerGrams directData pair0358 pair0041 358 41 5 2 2 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0358
    pair_query0041 holo_map005 holo_dim2 holo_nums2 entry_holo2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 0 41 38 12 2 17 14 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0335 ordered_query2785 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0490 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    41 0 38 9 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0376 ordered_query0038 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 0 41 5 9 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query2546
    ordered_query2752 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 41 0 5 12 2 5 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2587 ordered_query0005 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0140
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0358_0295 :
    rowColumnCheck integerGrams directData pair0358 295 = true :=
  row_decoded_column integerGrams directData pair0358 pair0295 295 pair_query0295.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0358 pair0295 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0358 pair0295 5 38 4 37 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0358.permutations
    pair_query0295.permutations (row_hnum_of_cached_queries integerGrams directData pair0358 pair0295 358 295 5 2 2 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0358
    pair_query0295 holo_map005 holo_dim2 holo_nums2 entry_holo2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 4 37 38 8 1 11 7 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0339 ordered_query2517 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0447 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    37 4 38 13 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0372 ordered_query0306 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 4 37 5 13 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2550
    ordered_query2484 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 37 4 5 8 1 17 1 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2583 ordered_query0273 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0681
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0358_0358 :
    rowColumnCheck integerGrams directData pair0358 358 = true :=
  row_decoded_column integerGrams directData pair0358 pair0358 358 pair_query0358.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0358 pair0358 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0358
    pair0358 5 38 5 38 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0358.permutations pair_query0358.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0358 pair0358 358 358 5 2 2 2 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0358 pair_query0358 holo_map005 holo_dim2
    holo_nums2 entry_holo2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 38 38 0 0 5 38 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0340
    ordered_query2584 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0373 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 38 5 38 5 2 2 2 28 1 1
    17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0373 ordered_query0373 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0058
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 5 38 5 5 2 11 11 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2551 ordered_query2551 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 38 5 5 0 0 38 5 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2584 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2551 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0358_0420 :
    rowColumnCheck integerGrams directData pair0358 420 = true :=
  row_decoded_column integerGrams directData pair0358 pair0420 420 pair_query0420.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0358 pair0420 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0358 pair0420 5 38 6 39 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0358.permutations
    pair_query0420.permutations (row_hnum_of_cached_queries integerGrams directData pair0358 pair0420 358 420 5 2 2 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0358
    pair_query0420 holo_map005 holo_dim2 holo_nums2 entry_holo2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 6 39 38 128 1 31 27 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0341 ordered_query2651 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 39 6 38 133 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0374 ordered_query0440 mixed_map133
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 6 39 5 133 3 10 9 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2552 ordered_query2618 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 38 39 6 5 128 1 37 21 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2585 ordered_query0407 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1501 (by decide +kernel) )) scalar063_00)

theorem coefficient_0358_0481 :
    rowColumnCheck integerGrams directData pair0358 481 = true :=
  row_decoded_column integerGrams directData pair0358 pair0481 481 pair_query0481.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0358 pair0481 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0358 pair0481 5 38 7 40 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0358.permutations
    pair_query0481.permutations (row_hnum_of_cached_queries integerGrams directData pair0358 pair0481 358 481 5 2 2 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0358
    pair_query0481 holo_map005 holo_dim2 holo_nums2 entry_holo2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 7 40 38 136 1 21 37 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0342 ordered_query2718 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0877 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 40 7 38 141 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0375 ordered_query0507 mixed_map141
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 7 40 5 141 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2553 ordered_query2685 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 38 40 7 5 136 1 27 31 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2586 ordered_query0474 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1111 (by decide +kernel) )) scalar063_00)

theorem coefficient_0358_0543 :
    rowColumnCheck integerGrams directData pair0358 543 = true :=
  row_decoded_column integerGrams directData pair0358 pair0543 543 pair_query0543.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0358 pair0543 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0358 pair0543 5 38 8 43 0 0 0 0 0 pair_query0358.permutations pair_query0543.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0358 pair0543 358 543 5 2 2 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0358 pair_query0543 holo_map005 holo_dim2 holo_nums2 entry_holo2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 8 43
    38 72 2 25 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0343 ordered_query2919 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0714 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 43 8 38 77 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0378 ordered_query0574 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 8 43 5 77 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2554 ordered_query2886 mixed_map077 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 43 8 5 72 2 5 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2589 ordered_query0541 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0160 (by decide +kernel) )) scalar065_10)

theorem coefficient_0358_0768 :
    rowColumnCheck integerGrams directData pair0358 768 = true :=
  row_decoded_column integerGrams directData pair0358 pair0768 768 pair_query0768.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0358 pair0768 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0358 pair0768 5 38 12 42 0 0 0 0 0 pair_query0358.permutations pair_query0768.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0358 pair0768 358 768 5 2 2 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0358 pair_query0768 holo_map005 holo_dim2 holo_nums2 entry_holo2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 12 42
    38 76 2 21 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0347 ordered_query2852 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0602 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 42 12 38 73 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0377 ordered_query0842 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 12 42 5 73 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2558 ordered_query2819 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 42 12 5 76 2 5 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2588 ordered_query0809 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0164 (by decide +kernel) )) scalar065_10)

theorem coefficient_0358_1174 :
    rowColumnCheck integerGrams directData pair0358 1174 = true :=
  row_decoded_column integerGrams directData pair0358 pair1174 1174 pair_query1174.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0358 pair1174 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0358 pair1174 5 38 20 44 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0358.permutations
    pair_query1174.permutations (row_hnum_of_cached_queries integerGrams directData pair0358 pair1174 358 1174 5 2 2 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0358
    pair_query1174 holo_map005 holo_dim2 holo_nums2 entry_holo2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 20 44 38 10 2 2 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0355 ordered_query2986 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    44 20 38 15 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0379 ordered_query1378 mixed_map015 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 20 44 5 15 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2566
    ordered_query2953 mixed_map015 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 44 20 5 10 2 5 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2590 ordered_query1345 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0151
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0358_1476 :
    rowColumnCheck integerGrams directData pair0358 1476 = true :=
  row_decoded_column integerGrams directData pair0358 pair1476 1476 pair_query1476.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0358 pair1476 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0358 pair1476 5 38 27 45 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0358.permutations
    pair_query1476.permutations (row_hnum_of_cached_queries integerGrams directData pair0358 pair1476 358 1476 5 2 2 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0358
    pair_query1476 holo_map005 holo_dim2 holo_nums2 entry_holo2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 27 45 38 42 2 2 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0362 ordered_query3053 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    45 27 38 47 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0380 ordered_query1847 mixed_map047 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 27 45 5 47 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2573
    ordered_query3020 mixed_map047 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 45 27 5 42 2 5 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2591 ordered_query1814 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0151
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0358_1729 :
    rowColumnCheck integerGrams directData pair0358 1729 = true :=
  row_decoded_column integerGrams directData pair0358 pair1729 1729 pair_query1729.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0358 pair1729 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0358 pair1729 5 38 34 46 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0358.permutations
    pair_query1729.permutations (row_hnum_of_cached_queries integerGrams directData pair0358 pair1729 358 1729 5 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0358
    pair_query1729 holo_map005 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 34 46 38 40 2 2 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0369 ordered_query3120 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0070 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 46 34 38 45 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0381 ordered_query2316 mixed_map045 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 34 46 5 45 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query2580 ordered_query3087 mixed_map045 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38
    46 34 5 40 2 5 11 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2592 ordered_query2283 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0151 (by decide +kernel) )) scalar063_05)

theorem coefficient_0358_2082 :
    rowColumnCheck integerGrams directData pair0358 2082 = true :=
  row_decoded_column integerGrams directData pair0358 pair2082 2082 pair_query2082.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0358 pair2082 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0358 pair2082 5 38 47 61 0 0 0 0 0 pair_query0358.permutations pair_query2082.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0358 pair2082 358 2082 5 2 2 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0358 pair_query2082 holo_map005 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 47
    61 38 29 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0382 ordered_query4125 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 61 47 38 24 2 2 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0396 ordered_query3187 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 47 61 5 24 2 25 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2593 ordered_query4092
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 61 47 5 29 3 14 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2607 ordered_query3154 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_0358_2148 :
    rowColumnCheck integerGrams directData pair0358 2148 = true :=
  row_decoded_column integerGrams directData pair0358 pair2148 2148 pair_query2148.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0358 pair2148 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0358 pair2148 5 38 51 57 0 0 0 0 0 pair_query0358.permutations pair_query2148.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0358 pair2148 358 2148 5 2 2 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0358 pair_query2148 holo_map005 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 51
    57 38 25 2 2 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0386 ordered_query3857 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 57 51 38 28 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0392 ordered_query3455 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 51 57 5 28 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2597 ordered_query3824 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 57 51 5 25 2 21 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2603 ordered_query3422 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) )) scalar065_10)

theorem coefficient_0358_2169 :
    rowColumnCheck integerGrams directData pair0358 2169 = true :=
  row_decoded_column integerGrams directData pair0358 pair2169 2169 pair_query2169.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0358 pair2169 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0358 pair2169 5 38 52 63 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0358.permutations
    pair_query2169.permutations (row_hnum_of_cached_queries integerGrams directData pair0358 pair2169 358 2169 5 2 2 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0358
    pair_query2169 holo_map005 holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 52 63 38 89 3 6 17 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0387 ordered_query4259 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 63 52 38 92 3 5 15 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0398 ordered_query3522 mixed_map092
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 52 63 5 92 3 16 13 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2598 ordered_query4226 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 38 63 52 5 89 3 14 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2609 ordered_query3489 mixed_map089
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) )) scalar063_02)

theorem coefficient_0358_2182 :
    rowColumnCheck integerGrams directData pair0358 2182 = true :=
  row_decoded_column integerGrams directData pair0358 pair2182 2182 pair_query2182.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0358 pair2182 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0358
    pair2182 5 38 53 62 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0358.permutations pair_query2182.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0358 pair2182 358 2182 5 2 2 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0358 pair_query2182 holo_map005 holo_dim2
    holo_nums2 entry_holo2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 53 62 38 93 3 5 17 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0388 ordered_query4192 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 62 53 38 88 3 6 15 18 (-1)
    (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0397 ordered_query3589 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 53 62 5 88 3 16 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2599 ordered_query4159
    mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 62 53 5 93 3 14 13 18 (-1) (-1) 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2608 ordered_query3556 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265 (by decide +kernel) )) scalar063_01)

theorem coefficient_0359_0236 :
    rowColumnCheck integerGrams directData pair0359 236 = true :=
  row_decoded_column integerGrams directData pair0359 pair0236 236 pair_query0236.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0359 pair0236 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0359 pair0236 5 39 3 41 0 0 0 0 0 pair_query0359.permutations pair_query0236.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0359 pair0236 359 236 133 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0359 pair_query0236 holo_map133 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 3
    41 39 140 2 18 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0338 ordered_query2786 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0518 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 41 3 39 9 2 2 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0376 ordered_query0240 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 3 41 5 9 2 18 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2616 ordered_query2752 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 41 3 5 140 2 5 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2654 ordered_query0206 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0149 (by decide +kernel) )) scalar065_10)

theorem coefficient_0359_0298 :
    rowColumnCheck integerGrams directData pair0359 298 = true :=
  row_decoded_column integerGrams directData pair0359 pair0298 298 pair_query0298.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0359 pair0298 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0359 pair0298 5 39 4 40 0 0 0 0 0 pair_query0359.permutations pair_query0298.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0359 pair0298 359 298 133 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0359 pair_query0298 holo_map133 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 4
    40 39 8 1 11 37 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0339 ordered_query2719 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0477 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 40 4 39 141 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0375 ordered_query0307 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0055
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 4 40 5 141 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2617 ordered_query2685 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 40 4 5 8 1 27 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2653 ordered_query0273 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1081 (by decide +kernel) )) scalar065_10)

theorem coefficient_0359_0359 :
    rowColumnCheck integerGrams directData pair0359 359 = true :=
  row_decoded_column integerGrams directData pair0359 pair0359 359 pair_query0359.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0359 pair0359 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0359
    pair0359 5 39 5 39 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0359.permutations pair_query0359.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0359 pair0359 359 359 133 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0359 pair_query0359 holo_map133
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 39 39 0 0 5 39 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0340 ordered_query2652 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 39 5
    39 133 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0374 ordered_query0374 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 5 39 5 133 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2618
    ordered_query2618 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 39 5 5 0 0 39 5 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2652 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2618 (by decide +kernel) )) scalar056_13)

theorem coefficient_0359_0419 :
    rowColumnCheck integerGrams directData pair0359 419 = true :=
  row_decoded_column integerGrams directData pair0359 pair0419 419 pair_query0419.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0359 pair0419 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0359
    pair0419 5 39 6 38 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0359.permutations pair_query0419.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0359 pair0419 359 419 133 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0359 pair_query0419
    holo_map133 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 6 38 39 128 1 31 37 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0341 ordered_query2585 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    38 6 39 5 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0373 ordered_query0441 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 6 38 5 5 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2619
    ordered_query2551 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 38 6 5 128 1 27 21 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2651 ordered_query0407 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1101
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0359_0478 :
    rowColumnCheck integerGrams directData pair0359 478 = true :=
  row_decoded_column integerGrams directData pair0359 pair0478 478 pair_query0478.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0359 pair0478 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0359 pair0478 5 39 7 37 0 0 0 0 0 pair_query0359.permutations pair_query0478.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0359 pair0478 359 478 133 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0359 pair_query0478 holo_map133 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 7
    37 39 136 1 21 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0342 ordered_query2518 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0847 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 37 7 39 13 3 2 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0372 ordered_query0508 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 7 37 5 13 3 9 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2620 ordered_query2484 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 37 7 5 136 1 17 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2650 ordered_query0474 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0711 (by decide +kernel) )) scalar065_10)

theorem coefficient_0359_0714 :
    rowColumnCheck integerGrams directData pair0359 714 = true :=
  row_decoded_column integerGrams directData pair0359 pair0714 714 pair_query0714.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0359 pair0714 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0359
    pair0714 5 39 11 43 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0359.permutations pair_query0714.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0359 pair0714 359 714 133 3 4 5 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0359 pair_query0714 holo_map133
    holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 11 43 39 200 2 26 14 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0346 ordered_query2920 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0742 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 43 11 39 77 3 5 4 18 (-1)
    1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0378 ordered_query0776 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0094
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 11 43 5 77 3 9 13 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2624 ordered_query2886
    mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 43 11 5 200 2 5 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2656 ordered_query0742 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0163 (by decide +kernel) )) scalar056_06)

theorem coefficient_0359_0927 :
    rowColumnCheck integerGrams directData pair0359 927 = true :=
  row_decoded_column integerGrams directData pair0359 pair0927 927 pair_query0927.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0359 pair0927 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0359 pair0927 5 39 15 42 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0359.permutations
    pair_query0927.permutations (row_hnum_of_cached_queries integerGrams directData pair0359 pair0927 359 927 133 3 4 6 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0359
    pair_query0927 holo_map133 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 15 42 39 204 2 22 14 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0350 ordered_query2853 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0630 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    42 15 39 73 3 6 4 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0377 ordered_query1044 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 15 42 5 73 3 9 12 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2628
    ordered_query2819 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 42 15 5 204 2 5 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2655 ordered_query1010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0167
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0359_2136 :
    rowColumnCheck integerGrams directData pair0359 2136 = true :=
  row_decoded_column integerGrams directData pair0359 pair2136 2136 pair_query2136.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0359 pair2136 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0359 pair2136 5 39 50 61 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0359.permutations
    pair_query2136.permutations (row_hnum_of_cached_queries integerGrams directData pair0359 pair2136 359 2136 133 3 4 7 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0359
    pair_query2136 holo_map133 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 50 61 39 157 3 3 17 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0385 ordered_query4126 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 61 50 39 24 2 2 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0396 ordered_query3389
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 50 61 5 24 2 26 11 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2663 ordered_query4092 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0739 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 61 50 5 157 3 14 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
    ordered_query2674 ordered_query3355 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) )) scalar056_01)

theorem coefficient_0359_2151 :
    rowColumnCheck integerGrams directData pair0359 2151 = true :=
  row_decoded_column integerGrams directData pair0359 pair2151 2151 pair_query2151.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0359 pair2151 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0359
    pair2151 5 39 51 60 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0359.permutations pair_query2151.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0359 pair2151 359 2151 133 3 4 8 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0359 pair_query2151 holo_map133
    holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 51 60 39 25 2 2 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0386 ordered_query4059 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 60 51 39 156 3 3 15 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0395 ordered_query3456 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 51 60 5 156 3 16 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2664 ordered_query4025
    mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 60 51 5 25 2 22 11 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2673 ordered_query3422 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627 (by decide +kernel) )) scalar056_06)

theorem coefficient_0360_0172 :
    rowColumnCheck integerGrams directData pair0360 172 = true :=
  row_decoded_column integerGrams directData pair0360 pair0172 172 pair_query0172.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0360 pair0172 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0360 pair0172 5 40 2 41 0 0 0 0 0 pair_query0360.permutations pair_query0172.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0360 pair0172 360 172 141 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0360 pair_query0172 holo_map141 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 2
    41 40 132 2 19 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0337 ordered_query2787 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0546 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 41 2 40 9 2 2 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0376 ordered_query0174 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 2 41 5 9 2 19 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2682 ordered_query2752 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 41 2 5 132 2 5 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2721 ordered_query0139 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0148 (by decide +kernel) )) scalar065_10)

theorem coefficient_0360_0297 :
    rowColumnCheck integerGrams directData pair0360 297 = true :=
  row_decoded_column integerGrams directData pair0360 pair0297 297 pair_query0297.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0360 pair0297 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0360 pair0297 5 40 4 39 0 0 0 0 0 pair_query0360.permutations pair_query0297.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0360 pair0297 360 297 141 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0360 pair_query0297 holo_map141 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 4
    39 40 8 1 11 27 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0339 ordered_query2653 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0467 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 39 4 40 133 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0374 ordered_query0308 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0073
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 4 39 5 133 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2684 ordered_query2618 mixed_map133 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 39 4 5 8 1 37 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2719 ordered_query0273 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1481 (by decide +kernel) )) scalar065_10)

theorem coefficient_0360_0360 :
    rowColumnCheck integerGrams directData pair0360 360 = true :=
  row_decoded_column integerGrams directData pair0360 pair0360 360 pair_query0360.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0360 pair0360 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0360
    pair0360 5 40 5 40 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0360.permutations pair_query0360.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0360 pair0360 360 360 141 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0360 pair_query0360 holo_map141
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 40 40 0 0 5 40 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0340 ordered_query2720 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0375 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 40 5
    40 141 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0375 ordered_query0375 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 5 40 5 141 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2685
    ordered_query2685 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 40 5 5 0 0 40 5 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2720 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2685 (by decide +kernel) )) scalar056_13)

theorem coefficient_0360_0418 :
    rowColumnCheck integerGrams directData pair0360 418 = true :=
  row_decoded_column integerGrams directData pair0360 pair0418 418 pair_query0418.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0360 pair0418 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0360 pair0418 5 40 6 37 0 0 0 0 0 pair_query0360.permutations pair_query0418.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0360 pair0418 360 418 141 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0360 pair_query0418 holo_map141 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 6
    37 40 128 1 31 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0341 ordered_query2519 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1247 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 37 6 40 13 3 2 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0372 ordered_query0442 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 6 37 5 13 3 10 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2686 ordered_query2484 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 37 6 5 128 1 17 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2717 ordered_query0407 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0701 (by decide +kernel) )) scalar065_10)

theorem coefficient_0360_0479 :
    rowColumnCheck integerGrams directData pair0360 479 = true :=
  row_decoded_column integerGrams directData pair0360 pair0479 479 pair_query0479.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0360 pair0479 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0360
    pair0479 5 40 7 38 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0360.permutations pair_query0479.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0360 pair0479 360 479 141 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0360 pair_query0479
    holo_map141 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 7 38 40 136 1 21 27 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0342 ordered_query2586 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0867 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    38 7 40 5 2 2 4 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0373 ordered_query0509 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 7 38 5 5 2 13 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2687
    ordered_query2551 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0375 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 38 7 5 136 1 37 31 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2718 ordered_query0474 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1511
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0360_0658 :
    rowColumnCheck integerGrams directData pair0360 658 = true :=
  row_decoded_column integerGrams directData pair0360 pair0658 658 pair_query0658.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0360 pair0658 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0360 pair0658 5 40 10 43 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0360.permutations
    pair_query0658.permutations (row_hnum_of_cached_queries integerGrams directData pair0360 pair0658 360 658 141 3 3 5 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0360
    pair_query0658 holo_map141 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 10 43 40 192 2 27 14 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0345 ordered_query2921 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0770 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    43 10 40 77 3 5 3 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0378 ordered_query0710 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 10 43 5 77 3 10 13 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2690
    ordered_query2886 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 43 10 5 192 2 5 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2723 ordered_query0675 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0162
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0360_0875 :
    rowColumnCheck integerGrams directData pair0360 875 = true :=
  row_decoded_column integerGrams directData pair0360 pair0875 875 pair_query0875.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0360 pair0875 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0360
    pair0875 5 40 14 42 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0360.permutations pair_query0875.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0360 pair0875 360 875 141 3 3 6 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0360 pair_query0875 holo_map141
    holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 14 42 40 196 2 23 14 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0349 ordered_query2854 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0658 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 42 14 40 73 3 6 3 18 (-1)
    1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0377 ordered_query0978 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0111
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 14 42 5 73 3 10 12 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2694 ordered_query2819
    mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 42 14 5 196 2 5 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2722 ordered_query0943 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0166 (by decide +kernel) )) scalar056_06)

theorem coefficient_0360_2119 :
    rowColumnCheck integerGrams directData pair0360 2119 = true :=
  row_decoded_column integerGrams directData pair0360 pair2119 2119 pair_query2119.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0360 pair2119 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0360
    pair2119 5 40 49 61 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0360.permutations pair_query2119.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0360 pair2119 360 2119 141 3 3 7 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0360 pair_query2119 holo_map141
    holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 49 61 40 149 3 4 17 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0384 ordered_query4127 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 61 49 40 24 2 2 22 28 1
    (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0396 ordered_query3323 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 49 61 5 24 2 27 11 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2729
    ordered_query4092 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 61 49 5 149 3 14 9 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2741 ordered_query3288 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0261
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0360_2150 :
    rowColumnCheck integerGrams directData pair0360 2150 = true :=
  row_decoded_column integerGrams directData pair0360 pair2150 2150 pair_query2150.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0360 pair2150 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0360 pair2150 5 40 51 59 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0360.permutations
    pair_query2150.permutations (row_hnum_of_cached_queries integerGrams directData pair0360 pair2150 360 2150 141 3 3 8 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0360
    pair_query2150 holo_map141 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 51 59 40 25 2 2 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0386 ordered_query3993 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    59 51 40 148 3 4 15 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0394 ordered_query3457 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 51 59 5 148 3 16 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2731 ordered_query3958 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    59 51 5 25 2 23 11 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2739 ordered_query3422 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0655 (by decide +kernel) )) scalar056_02)

theorem coefficient_0361_0038 :
    rowColumnCheck integerGrams directData pair0361 38 = true :=
  row_decoded_column integerGrams directData pair0361 pair0038 38 pair_query0038.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0361 pair0038 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0361 pair0038 5 41 0 38 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0361.permutations
    pair_query0038.permutations (row_hnum_of_cached_queries integerGrams directData pair0361 pair0038 361 38 9 2 2 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0361
    pair_query0038 holo_map009 holo_dim2 holo_nums2 entry_holo2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 0 38 41 12 2 17 5 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0335 ordered_query2587 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0481 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    38 0 41 5 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0373 ordered_query0041 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 0 38 5 5 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query2747
    ordered_query2551 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 38 0 5 12 2 14 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2785 ordered_query0005 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0392
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0361_0103 :
    rowColumnCheck integerGrams directData pair0361 103 = true :=
  row_decoded_column integerGrams directData pair0361 pair0103 103 pair_query0103.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0361 pair0103 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0361 pair0103 5 41 1 37 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0361.permutations
    pair_query0103.permutations (row_hnum_of_cached_queries integerGrams directData pair0361 pair0103 361 103 9 2 2 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0361
    pair_query0103 holo_map009 holo_dim2 holo_nums2 entry_holo2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1 37 41 4 1 11 7 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0336 ordered_query2520 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0447 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    37 1 41 13 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0372 ordered_query0108 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 1 37 5 13 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2748
    ordered_query2484 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 37 1 5 4 1 17 1 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2784 ordered_query0072 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0681
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0361_0171 :
    rowColumnCheck integerGrams directData pair0361 171 = true :=
  row_decoded_column integerGrams directData pair0361 pair0171 171 pair_query0171.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0361 pair0171 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0361 pair0171 5 41 2 40 0 0 0 0 0 pair_query0361.permutations pair_query0171.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0361 pair0171 361 171 9 2 2 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0361 pair_query0171 holo_map009 holo_dim2 holo_nums2 entry_holo2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 2 40
    41 132 2 19 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0337 ordered_query2721 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0537 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 40 2 41 141 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0375 ordered_query0175 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 2 40 5 141 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2749 ordered_query2685 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 40 2 5 132 2 14 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2787 ordered_query0139 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0400 (by decide +kernel) )) scalar065_10)

theorem coefficient_0361_0234 :
    rowColumnCheck integerGrams directData pair0361 234 = true :=
  row_decoded_column integerGrams directData pair0361 pair0234 234 pair_query0234.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0361 pair0234 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0361 pair0234 5 41 3 39 0 0 0 0 0 pair_query0361.permutations pair_query0234.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0361 pair0234 361 234 9 2 2 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0361 pair_query0234 holo_map009 holo_dim2 holo_nums2 entry_holo2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 3 39
    41 140 2 18 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0338 ordered_query2654 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0509 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 39 3 41 133 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0374 ordered_query0242 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 3 39 5 133 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2750 ordered_query2618 mixed_map133 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 39 3 5 140 2 14 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2786 ordered_query0206 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0401 (by decide +kernel) )) scalar065_10)

theorem coefficient_0361_0361 :
    rowColumnCheck integerGrams directData pair0361 361 = true :=
  row_decoded_column integerGrams directData pair0361 pair0361 361 pair_query0361.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0361 pair0361 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0361
    pair0361 5 41 5 41 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0361.permutations pair_query0361.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0361 pair0361 361 361 9 2 2 2 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0361 pair_query0361 holo_map009 holo_dim2
    holo_nums2 entry_holo2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 41 41 0 0 5 41 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0340
    ordered_query2788 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 41 5 41 9 2 2 2 28 1 1
    17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0376 ordered_query0376 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0058
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 5 41 5 9 2 11 11 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2752 ordered_query2752 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 41 5 5 0 0 41 5 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2788 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2752 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0361_0600 :
    rowColumnCheck integerGrams directData pair0361 600 = true :=
  row_decoded_column integerGrams directData pair0361 pair0600 600 pair_query0600.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0361 pair0600 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0361 pair0600 5 41 9 42 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0361.permutations
    pair_query0600.permutations (row_hnum_of_cached_queries integerGrams directData pair0361 pair0600 361 600 9 2 2 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0361
    pair_query0600 holo_map009 holo_dim2 holo_nums2 entry_holo2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 9 42 41 64 1 31 27 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0344 ordered_query2855 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 42 9 41 73 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0377 ordered_query0644 mixed_map073
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 9 42 5 73 3 13 12 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2756 ordered_query2819 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 42 9 5 64 1 37 21 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2789 ordered_query0608 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1501 (by decide +kernel) )) scalar063_00)

theorem coefficient_0361_0823 :
    rowColumnCheck integerGrams directData pair0361 823 = true :=
  row_decoded_column integerGrams directData pair0361 pair0823 823 pair_query0823.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0361 pair0823 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0361 pair0823 5 41 13 43 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0361.permutations
    pair_query0823.permutations (row_hnum_of_cached_queries integerGrams directData pair0361 pair0823 361 823 9 2 2 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0361
    pair_query0823 holo_map009 holo_dim2 holo_nums2 entry_holo2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 13 43 41 68 1 21 37 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0348 ordered_query2922 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0877 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 43 13 41 77 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0378 ordered_query0912 mixed_map077
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 13 43 5 77 3 12 13 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2760 ordered_query2886 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 43 13 5 68 1 27 31 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2790 ordered_query0876 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1111 (by decide +kernel) )) scalar063_00)

theorem coefficient_0361_1030 :
    rowColumnCheck integerGrams directData pair0361 1030 = true :=
  row_decoded_column integerGrams directData pair0361 pair1030 1030 pair_query1030.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0361 pair1030 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0361 pair1030 5 41 17 44 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0361.permutations
    pair_query1030.permutations (row_hnum_of_cached_queries integerGrams directData pair0361 pair1030 361 1030 9 2 2 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0361
    pair_query1030 holo_map009 holo_dim2 holo_nums2 entry_holo2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 17 44 41 6 2 2 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0352 ordered_query2989 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    44 17 41 15 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0379 ordered_query1180 mixed_map015 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 17 44 5 15 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2764
    ordered_query2953 mixed_map015 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 44 17 5 6 2 5 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2791 ordered_query1144 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0151
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0361_1353 :
    rowColumnCheck integerGrams directData pair0361 1353 = true :=
  row_decoded_column integerGrams directData pair0361 pair1353 1353 pair_query1353.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0361 pair1353 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0361 pair1353 5 41 24 45 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0361.permutations
    pair_query1353.permutations (row_hnum_of_cached_queries integerGrams directData pair0361 pair1353 361 1353 9 2 2 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0361
    pair_query1353 holo_map009 holo_dim2 holo_nums2 entry_holo2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 24 45 41 38 2 2 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0359 ordered_query3056 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    45 24 41 47 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0380 ordered_query1649 mixed_map047 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 24 45 5 47 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2771
    ordered_query3020 mixed_map047 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 45 24 5 38 2 5 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2792 ordered_query1613 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0151
    (by decide +kernel) )) scalar063_05)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
