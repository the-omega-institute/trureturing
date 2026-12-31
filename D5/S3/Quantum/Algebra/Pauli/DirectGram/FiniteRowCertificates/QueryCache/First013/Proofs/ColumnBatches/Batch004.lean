/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First013/Proofs/ColumnBatches/Batch004
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First013/Proofs/ColumnBatches/Batch004.coefficient_0814_0356
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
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

theorem coefficient_0814_0356 :
    rowColumnCheck integerGrams directData pair0814 356 = true :=
  row_decoded_column integerGrams directData pair0814 pair0356 356 pair_query0356.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0814 pair0356 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0814
    pair0356 13 34 5 36 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0814.permutations pair_query0356.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0814 pair0356 814 356 108 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0814 pair_query0356
    holo_map108 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 5 36 34 68 1 31 36 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0876 ordered_query2446 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    36 5 34 40 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0907 ordered_query0369 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 5 36 13 40 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2283 ordered_query2425 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 34 36 5 13 68 1 26 21 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2314 ordered_query0348 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1061 (by decide +kernel) )) scalar036_01)

theorem coefficient_0814_0531 :
    rowColumnCheck integerGrams directData pair0814 531 = true :=
  row_decoded_column integerGrams directData pair0814 pair0531 531 pair_query0531.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0814 pair0531 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0814 pair0531 13 34 8 31 0 0 0 0 0 pair_query0814.permutations pair_query0531.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0814 pair0531 814 531 108 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0814 pair_query0531 holo_map108 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 8
    31 34 12 2 25 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0879 ordered_query2111 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0704 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 31 8 34 96 2 2 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0902 ordered_query0570 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 8 31 13 96 2 19 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2286 ordered_query2090 First066Data.first066_mixed_map096
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 31 8 13 12 2 13 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2309
    ordered_query0549 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0384 (by decide +kernel) )) scalar065_10)

theorem coefficient_0814_0588 :
    rowColumnCheck integerGrams directData pair0814 588 = true :=
  row_decoded_column integerGrams directData pair0814 pair0588 588 pair_query0588.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0814 pair0588 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0814 pair0588 13 34 9 30 0 0 0 0 0 pair_query0814.permutations pair_query0588.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0814 pair0588 814 588 108 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0814 pair_query0588 holo_map108 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9
    30 34 4 1 31 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0880 ordered_query2044 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1246 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 30 9 34 104 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0901 ordered_query0637 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0041
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 9 30 13 104 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2287 ordered_query2023 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 30 9 13 4 1 16 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2308 ordered_query0616 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0661 (by decide +kernel) )) scalar065_10)

theorem coefficient_0814_0648 :
    rowColumnCheck integerGrams directData pair0814 648 = true :=
  row_decoded_column integerGrams directData pair0814 pair0648 648 pair_query0648.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0814 pair0648 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0814
    pair0648 13 34 10 33 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0814.permutations pair_query0648.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0814 pair0648 814 648 108 3 6 3 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0814 pair_query0648 holo_map108
    holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 10 33 34 132 2 27 4 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0881 ordered_query2245 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0760 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 33 10 34 232 3 3 5 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0904 ordered_query0704 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0059
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 10 33 13 232 3 13 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2288 ordered_query2224
    mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 33 10 13 132 2 13 22 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2311 ordered_query0683 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0386
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0814_0703 :
    rowColumnCheck integerGrams directData pair0814 703 = true :=
  row_decoded_column integerGrams directData pair0814 pair0703 703 pair_query0703.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0814 pair0703 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0814 pair0703 13 34 11 32 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0814.permutations
    pair_query0703.permutations (row_hnum_of_cached_queries integerGrams directData pair0814 pair0703 814 703 108 3 6 4 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0814
    pair_query0703 holo_map108 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 11 32 34 140 2 26 4 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0882 ordered_query2178 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0732 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    32 11 34 224 3 4 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0903 ordered_query0771 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 11 32 13 224 3 13 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2289 ordered_query2157 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34
    32 11 13 140 2 13 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2310 ordered_query0750 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0387 (by decide +kernel) )) scalar056_02)

theorem coefficient_0814_0814 :
    rowColumnCheck integerGrams directData pair0814 814 = true :=
  row_decoded_column integerGrams directData pair0814 pair0814 814 pair_query0814.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0814 pair0814 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0814
    pair0814 13 34 13 34 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0814.permutations pair_query0814.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0814 pair0814 814 814 108 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0814 pair_query0814 holo_map108
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 34 34 0 0 13 34 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0884 ordered_query2312 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0905 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 34
    13 34 108 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0905 ordered_query0905 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 13 34 13 108 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2291
    ordered_query2291 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 34 13 13 0 0 34 13 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2312 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2291 (by decide +kernel) )) scalar056_13)

theorem coefficient_0814_1014 :
    rowColumnCheck integerGrams directData pair0814 1014 = true :=
  row_decoded_column integerGrams directData pair0814 pair1014 1014 pair_query1014.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0814 pair1014 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0814
    pair1014 13 34 17 28 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0814.permutations pair_query1014.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0814 pair1014 814 1014 108 3 6 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0814 pair_query1014
    holo_map108 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 17 28 34 66 2 2 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0888 ordered_query1910 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    28 17 34 46 3 6 14 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0899 ordered_query1173 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 17 28 13 46 3 17 12 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2295
    ordered_query1889 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 28 17 13 66 2 27 11 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2306 ordered_query1152 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0814_1200 :
    rowColumnCheck integerGrams directData pair0814 1200 = true :=
  row_decoded_column integerGrams directData pair0814 pair1200 1200 pair_query1200.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0814 pair1200 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0814 pair1200 13 34 21 24 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0814.permutations
    pair_query1200.permutations (row_hnum_of_cached_queries integerGrams directData pair0814 pair1200 814 1200 108 3 6 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0814
    pair_query1200 holo_map108 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 21 24 34 14 3 6 14 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0892 ordered_query1642 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    24 21 34 98 2 2 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0895 ordered_query1441 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 21 24 13 98 2 27 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2299
    ordered_query1621 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 24 21 13 14 3 17 12 18 1 1
    (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2302 ordered_query1420 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318
    (by decide +kernel) )) scalar056_01)

theorem coefficient_0815_0100 :
    rowColumnCheck integerGrams directData pair0815 100 = true :=
  row_decoded_column integerGrams directData pair0815 pair0100 100 pair_query0100.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0815 pair0100 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0815 pair0100 13 35 1 34 0 0 0 0 0 pair_query0815.permutations pair_query0100.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0815 pair0100 815 100 44 3 6 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0815 pair_query0100 holo_map044 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 1 34
    35 64 1 11 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0872 ordered_query2313 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0476 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 34 1 35 108 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0905 ordered_query0102 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 1 34 13 108 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2346 ordered_query2291 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 34 1 13 64 1 26 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2379 ordered_query0080 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1041 (by decide +kernel) )) scalar065_10)

theorem coefficient_0815_0289 :
    rowColumnCheck integerGrams directData pair0815 289 = true :=
  row_decoded_column integerGrams directData pair0815 pair0289 289 pair_query0289.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0815 pair0289 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0815 pair0289 13 35 4 31 0 0 0 0 0 pair_query0815.permutations pair_query0289.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0815 pair0289 815 289 44 3 6 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0815 pair_query0289 holo_map044 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 4 31
    35 76 2 25 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0875 ordered_query2112 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0704 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 31 4 35 96 2 2 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0902 ordered_query0303 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 4 31 13 96 2 18 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2349 ordered_query2090 First066Data.first066_mixed_map096
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 31 4 13 76 2 13 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query2376 ordered_query0281 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0384 (by decide +kernel) )) scalar065_10)

theorem coefficient_0815_0350 :
    rowColumnCheck integerGrams directData pair0815 350 = true :=
  row_decoded_column integerGrams directData pair0815 pair0350 350 pair_query0350.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0815 pair0350 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0815 pair0350 13 35 5 30 0 0 0 0 0 pair_query0815.permutations pair_query0350.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0815 pair0350 815 350 44 3 6 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0815 pair_query0350 holo_map044 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 5 30
    35 68 1 31 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0876 ordered_query2045 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1246 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 30 5 35 104 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0901 ordered_query0370 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0042
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 5 30 13 104 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2350 ordered_query2023 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 30 5 13 68 1 16 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2375 ordered_query0348 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0661 (by decide +kernel) )) scalar065_10)

theorem coefficient_0815_0414 :
    rowColumnCheck integerGrams directData pair0815 414 = true :=
  row_decoded_column integerGrams directData pair0815 pair0414 414 pair_query0414.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0815 pair0414 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0815 pair0414 13 35 6 33 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0815.permutations
    pair_query0414.permutations (row_hnum_of_cached_queries integerGrams directData pair0815 pair0414 815 414 44 3 6 3 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0815
    pair_query0414 holo_map044 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 6 33 35 196 2 27 4 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0877 ordered_query2246 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0760 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    33 6 35 232 3 3 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0904 ordered_query0437 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 6 33 13 232 3 12 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2351 ordered_query2224 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    33 6 13 196 2 13 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2378 ordered_query0415 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0386 (by decide +kernel) )) scalar056_02)

theorem coefficient_0815_0473 :
    rowColumnCheck integerGrams directData pair0815 473 = true :=
  row_decoded_column integerGrams directData pair0815 pair0473 473 pair_query0473.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0815 pair0473 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0815
    pair0473 13 35 7 32 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0815.permutations pair_query0473.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0815 pair0473 815 473 44 3 6 4 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0815 pair_query0473 holo_map044
    holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 7 32 35 204 2 26 4 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0878 ordered_query2179 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0732 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 32 7 35 224 3 4 6 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0903 ordered_query0504 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0078
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 7 32 13 224 3 12 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2352 ordered_query2157
    mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 32 7 13 204 2 13 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2377 ordered_query0482 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0387 (by decide +kernel) )) scalar056_06)

theorem coefficient_0815_0594 :
    rowColumnCheck integerGrams directData pair0815 594 = true :=
  row_decoded_column integerGrams directData pair0815 pair0594 594 pair_query0594.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0815 pair0594 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0815
    pair0594 13 35 9 36 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0815.permutations pair_query0594.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0815 pair0594 815 594 44 3 6 5 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0815 pair_query0594 holo_map044
    holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9 36 35 4 1 31 36 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0880 ordered_query2447 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 36 9 35 40 2 4 3 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0907 ordered_query0638 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 9 36 13 40 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2354
    ordered_query2425 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 36 9 13 4 1 26 21 40
    1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2381 ordered_query0616 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1061
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0815_0815 :
    rowColumnCheck integerGrams directData pair0815 815 = true :=
  row_decoded_column integerGrams directData pair0815 pair0815 815 pair_query0815.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0815 pair0815 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0815
    pair0815 13 35 13 35 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0815.permutations pair_query0815.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0815 pair0815 815 815 44 3 6 6 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0815 pair_query0815 holo_map044 holo_dim3
    holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 35 35 0 0 13 35 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0884
    ordered_query2380 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0906 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 35 13 35 44 3 6 6 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0906 ordered_query0906 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0114
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 13 35 13 44 3 12 12 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2358 ordered_query2358
    mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 35 13 13 0 0 35 13 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2380 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2358 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0815_1013 :
    rowColumnCheck integerGrams directData pair0815 1013 = true :=
  row_decoded_column integerGrams directData pair0815 pair1013 1013 pair_query1013.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0815 pair1013 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0815 pair1013 13 35 17 27 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0815.permutations
    pair_query1013.permutations (row_hnum_of_cached_queries integerGrams directData pair0815 pair1013 815 1013 44 3 6 8 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0815
    pair_query1013 holo_map044 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 17 27 35 66 2 2 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0888 ordered_query1844 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    27 17 35 110 3 6 14 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0898 ordered_query1174 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 17 27 13 110 3 17 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2362 ordered_query1822 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    27 17 13 66 2 26 11 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2372 ordered_query1152 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0739 (by decide +kernel) )) scalar056_02)

theorem coefficient_0815_1154 :
    rowColumnCheck integerGrams directData pair0815 1154 = true :=
  row_decoded_column integerGrams directData pair0815 pair1154 1154 pair_query1154.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0815 pair1154 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0815
    pair1154 13 35 20 24 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0815.permutations pair_query1154.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0815 pair1154 815 1154 44 3 6 7 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0815 pair_query1154 holo_map044
    holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 20 24 35 78 3 6 14 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0891 ordered_query1643 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 24 20 35 98 2 2 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0895 ordered_query1375 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0079
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 20 24 13 98 2 26 11 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2365 ordered_query1621 mixed_map098
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0739 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 24 20 13 78 3 17 12 18 1 (-1) (-23290947369021169875057275970)
    23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2369 ordered_query1353 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) )) scalar056_05)

theorem coefficient_0816_0031 :
    rowColumnCheck integerGrams directData pair0816 31 = true :=
  row_decoded_column integerGrams directData pair0816 pair0031 31 pair_query0031.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0816 pair0031 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0816 pair0031 13 36 0 31 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0816.permutations
    pair_query0031.permutations (row_hnum_of_cached_queries integerGrams directData pair0816 pair0031 816 31 40 2 4 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0816
    pair_query0031 holo_map040 holo_dim2 holo_nums2 entry_holo2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 0 31 36 72 2 17 4 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0871 ordered_query2113 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0480 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    31 0 36 96 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0902 ordered_query0036 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 0 31 13 96 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2412 ordered_query2090 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 36 31 0 13 72 2 13 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2443 ordered_query0013 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0364 (by decide +kernel) )) scalar063_04)

theorem coefficient_0816_0096 :
    rowColumnCheck integerGrams directData pair0816 96 = true :=
  row_decoded_column integerGrams directData pair0816 pair0096 96 pair_query0096.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0816 pair0096 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0816 pair0096 13 36 1 30 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0816.permutations
    pair_query0096.permutations (row_hnum_of_cached_queries integerGrams directData pair0816 pair0096 816 96 40 2 4 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0816
    pair_query0096 holo_map040 holo_dim2 holo_nums2 entry_holo2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 1 30 36 64 1 11 6 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0872 ordered_query2046 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0446 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    30 1 36 104 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0901 ordered_query0103 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 1 30 13 104 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2413
    ordered_query2023 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 30 1 13 64 1 16 1 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2442 ordered_query0080 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0641
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0816_0164 :
    rowColumnCheck integerGrams directData pair0816 164 = true :=
  row_decoded_column integerGrams directData pair0816 pair0164 164 pair_query0164.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0816 pair0164 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0816 pair0164 13 36 2 33 0 0 0 0 0 pair_query0816.permutations pair_query0164.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0816 pair0164 816 164 40 2 4 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0816 pair_query0164 holo_map040 holo_dim2 holo_nums2 entry_holo2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 2 33
    36 192 2 19 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0873 ordered_query2247 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0536 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 33 2 36 232 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0904 ordered_query0170 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 2 33 13 232 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2414 ordered_query2224 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 33 2 13 192 2 13 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2445 ordered_query0147 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0372 (by decide +kernel) )) scalar065_10)

theorem coefficient_0816_0227 :
    rowColumnCheck integerGrams directData pair0816 227 = true :=
  row_decoded_column integerGrams directData pair0816 pair0227 227 pair_query0227.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0816 pair0227 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0816 pair0227 13 36 3 32 0 0 0 0 0 pair_query0816.permutations pair_query0227.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0816 pair0227 816 227 40 2 4 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0816 pair_query0227 holo_map040 holo_dim2 holo_nums2 entry_holo2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 3 32
    36 200 2 18 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0874 ordered_query2180 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0508 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 32 3 36 224 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0903 ordered_query0237 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 3 32 13 224 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2415 ordered_query2157 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 32 3 13 200 2 13 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2444 ordered_query0214 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0373 (by decide +kernel) )) scalar065_10)

theorem coefficient_0816_0354 :
    rowColumnCheck integerGrams directData pair0816 354 = true :=
  row_decoded_column integerGrams directData pair0816 pair0354 354 pair_query0354.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0816 pair0354 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0816 pair0354 13 36 5 34 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0816.permutations
    pair_query0354.permutations (row_hnum_of_cached_queries integerGrams directData pair0816 pair0354 816 354 40 2 4 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0816
    pair_query0354 holo_map040 holo_dim2 holo_nums2 entry_holo2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 5 34 36 68 1 31 26 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0876 ordered_query2314 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 34 5 36 108 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0905 ordered_query0371 mixed_map108
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 5 34 13 108 3 13 12 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2417 ordered_query2291 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 36 34 5 13 68 1 36 21 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2446 ordered_query0348 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1461 (by decide +kernel) )) scalar063_00)

theorem coefficient_0816_0593 :
    rowColumnCheck integerGrams directData pair0816 593 = true :=
  row_decoded_column integerGrams directData pair0816 pair0593 593 pair_query0593.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0816 pair0593 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0816 pair0593 13 36 9 35 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0816.permutations
    pair_query0593.permutations (row_hnum_of_cached_queries integerGrams directData pair0816 pair0593 816 593 40 2 4 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0816
    pair_query0593 holo_map040 holo_dim2 holo_nums2 entry_holo2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9 35 36 4 1 31 26 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0880 ordered_query2381 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    35 9 36 44 3 6 5 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0906 ordered_query0639 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 9 35 13 44 3 13 12 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2421
    ordered_query2358 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 35 9 13 4 1 36 21 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2447 ordered_query0616 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1461
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0816_0816 :
    rowColumnCheck integerGrams directData pair0816 816 = true :=
  row_decoded_column integerGrams directData pair0816 pair0816 816 pair_query0816.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0816 pair0816 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0816
    pair0816 13 36 13 36 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0816.permutations pair_query0816.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0816 pair0816 816 816 40 2 4 4 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0816 pair_query0816 holo_map040 holo_dim2
    holo_nums2 entry_holo2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 36 36 0 0 13 36 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0884
    ordered_query2448 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0907 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 36 13 36 40 2 4 4 28
    1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0907 ordered_query0907 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 13 36 13 40 2 13 13 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2425
    ordered_query2425 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0377 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 36 13 13 0 0 36 13 67
    1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2448 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2425 (by decide +kernel) )) scalar063_06)

theorem coefficient_0816_0960 :
    rowColumnCheck integerGrams directData pair0816 960 = true :=
  row_decoded_column integerGrams directData pair0816 pair0960 960 pair_query0960.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0816 pair0960 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0816 pair0960 13 36 16 24 0 0 0 0 0 pair_query0816.permutations pair_query0960.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0816 pair0960 816 960 40 2 4 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0816 pair_query0960 holo_map040 holo_dim2 holo_nums2 entry_holo2_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    16 24 36 74 3 2 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0887 ordered_query1644 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0050 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 24 16 36 98 2 2 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0895 ordered_query1108 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 16 24 13 98 2 25 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2428 ordered_query1621 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 24 16 13 74 3 17 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2436 ordered_query1085 mixed_map074
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) )) scalar065_10)

theorem coefficient_0816_1009 :
    rowColumnCheck integerGrams directData pair0816 1009 = true :=
  row_decoded_column integerGrams directData pair0816 pair1009 1009 pair_query1009.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0816 pair1009 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0816 pair1009 13 36 17 23 0 0 0 0 0 pair_query0816.permutations pair_query1009.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0816 pair1009 816 1009 40 2 4 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0816 pair_query1009 holo_map040 holo_dim2 holo_nums2 entry_holo2_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    17 23 36 66 2 2 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0888 ordered_query1577 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0076 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 23 17 36 106 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0894 ordered_query1175 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 17 23 13 106 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2429 ordered_query1554 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 23 17 13 66 2 25 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2435 ordered_query1152 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) )) scalar065_10)

theorem coefficient_0816_1061 :
    rowColumnCheck integerGrams directData pair0816 1061 = true :=
  row_decoded_column integerGrams directData pair0816 pair1061 1061 pair_query1061.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0816 pair1061 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0816 pair1061 13 36 18 26 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0816.permutations
    pair_query1061.permutations (row_hnum_of_cached_queries integerGrams directData pair0816 pair1061 816 1061 40 2 4 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0816
    pair_query1061 holo_map040 holo_dim2 holo_nums2 entry_holo2_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 18 26 36 194 3 4 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0889 ordered_query1778 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    26 18 36 234 3 3 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0897 ordered_query1242 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 18 26 13 234 3 17 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2430 ordered_query1755 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36
    26 18 13 194 3 17 9 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2438 ordered_query1219 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0315 (by decide +kernel) )) scalar063_02)

theorem coefficient_0816_1108 :
    rowColumnCheck integerGrams directData pair0816 1108 = true :=
  row_decoded_column integerGrams directData pair0816 pair1108 1108 pair_query1108.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0816 pair1108 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0816
    pair1108 13 36 19 25 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0816.permutations pair_query1108.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0816 pair1108 816 1108 40 2 4 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0816 pair_query1108 holo_map040
    holo_dim2 holo_nums2 entry_holo2_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 19 25 36 202 3 3 14 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0890 ordered_query1711 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 25 19 36 226 3 4 14 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0896 ordered_query1309 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 19 25 13 226 3 17 9 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2431 ordered_query1688
    mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 25 19 13 202 3 17 10 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2437 ordered_query1286 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0816_1851 :
    rowColumnCheck integerGrams directData pair0816 1851 = true :=
  row_decoded_column integerGrams directData pair0816 pair1851 1851 pair_query1851.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0816 pair1851 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0816 pair1851 13 36 38 46 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0816.permutations
    pair_query1851.permutations (row_hnum_of_cached_queries integerGrams directData pair0816 pair1851 816 1851 40 2 4 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0816
    pair_query1851 holo_map040 holo_dim2 holo_nums2 entry_holo2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 38 46 36 65 2 2 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0909 ordered_query3118 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    46 38 36 105 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0917 ordered_query2582 mixed_map105 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 38 46 13 105 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2450
    ordered_query3095 mixed_map105 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 46 38 13 65 2 7 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2458 ordered_query2559 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0207
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0816_2096 :
    rowColumnCheck integerGrams directData pair0816 2096 = true :=
  row_decoded_column integerGrams directData pair0816 pair2096 2096 pair_query2096.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0816 pair2096 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0816 pair2096 13 36 48 56 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0816.permutations
    pair_query2096.permutations (row_hnum_of_cached_queries integerGrams directData pair0816 pair2096 816 2096 40 2 4 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0816
    pair_query2096 holo_map040 holo_dim2 holo_nums2 entry_holo2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 48 56 36 81 2 2 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0919 ordered_query3788 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    56 48 36 121 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0927 ordered_query3252 mixed_map121 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 48 56 13 121 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2460
    ordered_query3765 mixed_map121 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 56 48 13 81 2 7 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2468 ordered_query3229 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0207
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0816_2241 :
    rowColumnCheck integerGrams directData pair0816 2241 = true :=
  row_decoded_column integerGrams directData pair0816 pair2241 2241 pair_query2241.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0816 pair2241 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0816 pair2241 13 36 58 66 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0816.permutations
    pair_query2241.permutations (row_hnum_of_cached_queries integerGrams directData pair0816 pair2241 816 2241 40 2 4 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0816
    pair_query2241 holo_map040 holo_dim2 holo_nums2 entry_holo2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 58 66 36 80 2 2 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0929 ordered_query4458 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0072 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 66 58 36 120 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0937 ordered_query3922 First066Data.first066_mixed_map120
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 58 66 13 120 4 2 5 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2470 ordered_query4435 First066Data.first066_mixed_map120 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 36 66 58 13 80 2 7 11 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2478 ordered_query3899
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0207 (by decide +kernel) )) scalar063_05)

theorem coefficient_0817_0109 :
    rowColumnCheck integerGrams directData pair0817 109 = true :=
  row_decoded_column integerGrams directData pair0817 pair0109 109 pair_query0109.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0817 pair0109 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0817
    pair0109 13 37 1 43 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0817.permutations pair_query0109.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0817 pair0109 817 109 73 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0817 pair_query0109 holo_map073
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 1 43 37 64 1 11 17 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0872 ordered_query2918 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0457 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 43 1 37 9 2 4 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0914 ordered_query0104 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0113 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 37 1 43 13 9 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2480 ordered_query2894 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 43 1 13 64 1 7 1 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2522 ordered_query0080 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0281 (by decide +kernel) )) scalar036_02)

theorem coefficient_0817_0362 :
    rowColumnCheck integerGrams directData pair0817 362 = true :=
  row_decoded_column integerGrams directData pair0817 pair0362 362 pair_query0362.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0817 pair0362 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0817 pair0362 13 37 5 42 0 0 0 0 0 pair_query0817.permutations pair_query0362.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0817 pair0362 817 362 73 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0817 pair_query0362 holo_map073 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 5
    42 37 68 1 31 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0876 ordered_query2851 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1257 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 42 5 37 13 3 6 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0913 ordered_query0372 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 5 42 13 13 3 7 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2484 ordered_query2827 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 42 5 13 68 1 7 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2521 ordered_query0348 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0301 (by decide +kernel) )) scalar065_10)

theorem coefficient_0817_0599 :
    rowColumnCheck integerGrams directData pair0817 599 = true :=
  row_decoded_column integerGrams directData pair0817 pair0599 599 pair_query0599.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0817 pair0599 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0817 pair0599 13 37 9 41 0 0 0 0 0 pair_query0817.permutations pair_query0599.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0817 pair0599 817 599 73 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0817 pair_query0599 holo_map073 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9
    41 37 4 1 31 17 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0880 ordered_query2784 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1257 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 41 9 37 77 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0912 ordered_query0640 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0110
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 9 41 13 77 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2488 ordered_query2760 mixed_map077 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 41 9 13 4 1 7 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2520 ordered_query0616 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0301 (by decide +kernel) )) scalar065_10)

theorem coefficient_0817_0764 :
    rowColumnCheck integerGrams directData pair0817 764 = true :=
  row_decoded_column integerGrams directData pair0817 pair0764 764 pair_query0764.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0817 pair0764 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0817
    pair0764 13 37 12 38 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0817.permutations pair_query0764.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0817 pair0764 817 764 73 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0817 pair_query0764 holo_map073
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 12 38 37 8 1 13 17 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0883 ordered_query2583 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0537 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 38 12 37 65 2 2 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0909 ordered_query0841 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0057 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 37 12 38 13 65 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2491 ordered_query2559 mixed_map065
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 38 12 13 8 1 7 3 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2517 ordered_query0817 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0283 (by decide +kernel) )) scalar036_02)

theorem coefficient_0817_0817 :
    rowColumnCheck integerGrams directData pair0817 817 = true :=
  row_decoded_column integerGrams directData pair0817 pair0817 817 pair_query0817.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0817 pair0817 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0817 pair0817 13 37 13 37 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0817.permutations
    pair_query0817.permutations (row_hnum_of_cached_queries integerGrams directData pair0817 pair0817 817 817 73 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0817
    pair_query0817 holo_map073 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 37 37 0 0 13 37 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0884 ordered_query2516 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0908 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 37 13 37 73 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0908 ordered_query0908 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 13 37 13 73 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query2492 ordered_query2492 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    37 13 13 0 0 37 13 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2516 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2492 (by decide +kernel) )) scalar036_03)

theorem coefficient_0817_0873 :
    rowColumnCheck integerGrams directData pair0817 873 = true :=
  row_decoded_column integerGrams directData pair0817 pair0873 873 pair_query0873.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0817 pair0873 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0817 pair0873 13 37 14 40 0 0 0 0 0 pair_query0817.permutations pair_query0873.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0817 pair0873 817 873 73 3 2 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0817 pair_query0873 holo_map073 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 14 40
    37 128 1 33 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0885 ordered_query2717 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1337 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 40 14 37 201 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0911 ordered_query0975 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 14 40 13 201 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2493 ordered_query2693 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 40 14 13 128 1 7 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2519 ordered_query0951
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0303 (by decide +kernel) )) scalar065_10)

theorem coefficient_0817_0924 :
    rowColumnCheck integerGrams directData pair0817 924 = true :=
  row_decoded_column integerGrams directData pair0817 pair0924 924 pair_query0924.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0817 pair0924 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0817 pair0924 13 37 15 39 0 0 0 0 0 pair_query0817.permutations pair_query0924.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0817 pair0924 817 924 73 3 2 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0817 pair_query0924 holo_map073 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 15 39
    37 136 1 23 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0886 ordered_query2650 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0937 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 39 15 37 193 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0910 ordered_query1042 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 15 39 13 193 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2494 ordered_query2626 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 39 15 13 136 1 7 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2518 ordered_query1018
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0313 (by decide +kernel) )) scalar065_10)

theorem coefficient_0817_2103 :
    rowColumnCheck integerGrams directData pair0817 2103 = true :=
  row_decoded_column integerGrams directData pair0817 pair2103 2103 pair_query2103.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0817 pair2103 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0817 pair2103 13 37 48 63 0 0 0 0 0 pair_query0817.permutations pair_query2103.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0817 pair2103 817 2103 73 3 2 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0817 pair_query2103 holo_map073 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 48
    63 37 81 2 2 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0919 ordered_query4258 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0081 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 63 48 37 24 2 4 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0934 ordered_query3253 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 48 63 13 24 2 24 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2527 ordered_query4234
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 63 48 13 81 2 20 11 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2542 ordered_query3229 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) )) scalar065_10)

theorem coefficient_0817_2178 :
    rowColumnCheck integerGrams directData pair0817 2178 = true :=
  row_decoded_column integerGrams directData pair0817 pair2178 2178 pair_query2178.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0817 pair2178 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0817 pair2178 13 37 53 58 0 0 0 0 0 pair_query0817.permutations pair_query2178.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0817 pair2178 817 2178 73 3 2 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0817 pair_query2178 holo_map073 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 53
    58 37 25 2 4 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0924 ordered_query3923 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 58 53 37 80 2 2 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0929 ordered_query3588 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 53 58 13 80 2 24 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2532 ordered_query3899
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 58 53 13 25 2 20 13 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2537 ordered_query3564 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) )) scalar065_10)

theorem coefficient_0818_0043 :
    rowColumnCheck integerGrams directData pair0818 43 = true :=
  row_decoded_column integerGrams directData pair0818 pair0043 43 pair_query0043.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0818 pair0043 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0818 pair0043 13 38 0 43 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0818.permutations
    pair_query0043.permutations (row_hnum_of_cached_queries integerGrams directData pair0818 pair0043 818 43 65 2 2 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0818
    pair_query0043 holo_map065 holo_dim2 holo_nums2 entry_holo2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 0 43 38 72 2 17 14 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0871 ordered_query2919 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0490 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    43 0 38 9 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0914 ordered_query0038 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 0 43 13 9 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query2546
    ordered_query2894 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 43 0 13 72 2 5 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2589 ordered_query0013 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0140
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0818_0300 :
    rowColumnCheck integerGrams directData pair0818 300 = true :=
  row_decoded_column integerGrams directData pair0818 pair0300 300 pair_query0300.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0818 pair0300 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0818 pair0300 13 38 4 42 0 0 0 0 0 pair_query0818.permutations pair_query0300.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0818 pair0300 818 300 65 2 2 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0818 pair_query0300 holo_map065 holo_dim2 holo_nums2 entry_holo2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 4
    42 38 76 2 25 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0875 ordered_query2852 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0714 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 42 4 38 13 3 6 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0913 ordered_query0306 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 4 42 13 13 3 8 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2550 ordered_query2827 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 42 4 13 76 2 5 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2588 ordered_query0281 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0160 (by decide +kernel) )) scalar065_10)

theorem coefficient_0818_0541 :
    rowColumnCheck integerGrams directData pair0818 541 = true :=
  row_decoded_column integerGrams directData pair0818 pair0541 541 pair_query0541.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0818 pair0541 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0818 pair0541 13 38 8 41 0 0 0 0 0 pair_query0818.permutations pair_query0541.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0818 pair0541 818 541 65 2 2 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0818 pair_query0541 holo_map065 holo_dim2 holo_nums2 entry_holo2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 8
    41 38 12 2 25 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0879 ordered_query2785 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0714 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 41 8 38 77 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0912 ordered_query0574 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 8 41 13 77 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2554 ordered_query2760 mixed_map077 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 41 8 13 12 2 5 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2587 ordered_query0549 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0160 (by decide +kernel) )) scalar065_10)

theorem coefficient_0818_0763 :
    rowColumnCheck integerGrams directData pair0818 763 = true :=
  row_decoded_column integerGrams directData pair0818 pair0763 763 pair_query0763.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0818 pair0763 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0818 pair0763 13 38 12 37 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0818.permutations
    pair_query0763.permutations (row_hnum_of_cached_queries integerGrams directData pair0818 pair0763 818 763 65 2 2 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0818
    pair_query0763 holo_map065 holo_dim2 holo_nums2 entry_holo2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 12 37 38 8 1 13 7 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0883 ordered_query2517 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0527 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    37 12 38 73 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0908 ordered_query0842 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 12 37 13 73 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2558
    ordered_query2492 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 37 12 13 8 1 17 3 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2583 ordered_query0817 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0683
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0818_0818 :
    rowColumnCheck integerGrams directData pair0818 818 = true :=
  row_decoded_column integerGrams directData pair0818 pair0818 818 pair_query0818.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0818 pair0818 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0818
    pair0818 13 38 13 38 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0818.permutations pair_query0818.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0818 pair0818 818 818 65 2 2 2 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0818 pair_query0818 holo_map065 holo_dim2
    holo_nums2 entry_holo2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 38 38 0 0 13 38 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0884
    ordered_query2584 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0909 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 38 13 38 65 2 2 2 28
    1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0909 ordered_query0909 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0058
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 13 38 13 65 2 11 11 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2559 ordered_query2559
    mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 38 13 13 0 0 38 13 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2584 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2559 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0818_0872 :
    rowColumnCheck integerGrams directData pair0818 872 = true :=
  row_decoded_column integerGrams directData pair0818 pair0872 872 pair_query0872.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0818 pair0872 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0818 pair0872 13 38 14 39 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0818.permutations
    pair_query0872.permutations (row_hnum_of_cached_queries integerGrams directData pair0818 pair0872 818 872 65 2 2 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0818
    pair_query0872 holo_map065 holo_dim2 holo_nums2 entry_holo2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 14 39 38 128 1 33 27 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0885 ordered_query2651 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1347 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 39 14 38 193 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0910 ordered_query0976 mixed_map193
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 14 39 13 193 3 10 9 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2560 ordered_query2626 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 38 39 14 13 128 1 37 23 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2585 ordered_query0951 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1503 (by decide +kernel) )) scalar063_00)

theorem coefficient_0818_0925 :
    rowColumnCheck integerGrams directData pair0818 925 = true :=
  row_decoded_column integerGrams directData pair0818 pair0925 925 pair_query0925.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0818 pair0925 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0818 pair0925 13 38 15 40 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0818.permutations
    pair_query0925.permutations (row_hnum_of_cached_queries integerGrams directData pair0818 pair0925 818 925 65 2 2 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0818
    pair_query0925 holo_map065 holo_dim2 holo_nums2 entry_holo2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 15 40 38 136 1 23 37 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0886 ordered_query2718 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0957 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 40 15 38 201 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0911 ordered_query1043 mixed_map201
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 15 40 13 201 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2561 ordered_query2693 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 38 40 15 13 136 1 27 33 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2586 ordered_query1018 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1113 (by decide +kernel) )) scalar063_00)

theorem coefficient_0818_1265 :
    rowColumnCheck integerGrams directData pair0818 1265 = true :=
  row_decoded_column integerGrams directData pair0818 pair1265 1265 pair_query1265.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0818 pair1265 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0818 pair1265 13 38 22 44 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0818.permutations
    pair_query1265.permutations (row_hnum_of_cached_queries integerGrams directData pair0818 pair1265 818 1265 65 2 2 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0818
    pair_query1265 holo_map065 holo_dim2 holo_nums2 entry_holo2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 22 44 38 10 2 4 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0893 ordered_query2986 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    44 22 38 75 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0915 ordered_query1512 mixed_map075 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 22 44 13 75 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2568
    ordered_query2961 mixed_map075 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 44 22 13 10 2 5 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2590 ordered_query1487 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0153
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0818_1553 :
    rowColumnCheck integerGrams directData pair0818 1553 = true :=
  row_decoded_column integerGrams directData pair0818 pair1553 1553 pair_query1553.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0818 pair1553 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0818 pair1553 13 38 29 45 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0818.permutations
    pair_query1553.permutations (row_hnum_of_cached_queries integerGrams directData pair0818 pair1553 818 1553 65 2 2 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0818
    pair_query1553 holo_map065 holo_dim2 holo_nums2 entry_holo2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 29 45 38 42 2 4 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0900 ordered_query3053 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    45 29 38 107 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0916 ordered_query1981 mixed_map107 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 29 45 13 107 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2575
    ordered_query3028 mixed_map107 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 45 29 13 42 2 5 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2591 ordered_query1956 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0153
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0818_1792 :
    rowColumnCheck integerGrams directData pair0818 1792 = true :=
  row_decoded_column integerGrams directData pair0818 pair1792 1792 pair_query1792.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0818 pair1792 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0818 pair1792 13 38 36 46 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0818.permutations
    pair_query1792.permutations (row_hnum_of_cached_queries integerGrams directData pair0818 pair1792 818 1792 65 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0818
    pair_query1792 holo_map065 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 36 46 38 40 2 4 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0907 ordered_query3120 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0126 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 46 36 38 105 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0917 ordered_query2450 mixed_map105 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 36 46 13 105 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query2582 ordered_query3095 mixed_map105 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38
    46 36 13 40 2 5 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2592 ordered_query2425 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0153 (by decide +kernel) )) scalar063_05)

theorem coefficient_0818_2084 :
    rowColumnCheck integerGrams directData pair0818 2084 = true :=
  row_decoded_column integerGrams directData pair0818 pair2084 2084 pair_query2084.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0818 pair2084 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0818 pair2084 13 38 47 63 0 0 0 0 0 pair_query0818.permutations pair_query2084.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0818 pair2084 818 2084 65 2 2 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0818 pair_query2084 holo_map065 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 47
    63 38 89 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0918 ordered_query4259 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 63 47 38 24 2 4 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0934 ordered_query3187 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 47 63 13 24 2 25 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2593 ordered_query4234
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 63 47 13 89 3 14 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2609 ordered_query3162 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_0818_2153 :
    rowColumnCheck integerGrams directData pair0818 2153 = true :=
  row_decoded_column integerGrams directData pair0818 pair2153 2153 pair_query2153.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0818 pair2153 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0818 pair2153 13 38 51 62 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0818.permutations
    pair_query2153.permutations (row_hnum_of_cached_queries integerGrams directData pair0818 pair2153 818 2153 65 2 2 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0818
    pair_query2153 holo_map065 holo_dim2 holo_nums2 entry_holo2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 51 62 38 93 3 6 17 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0922 ordered_query4192 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 62 51 38 28 3 6 15 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0933 ordered_query3455 mixed_map028
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 51 62 13 28 3 16 12 18 (-1) 1 11852506673156797882089775920
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2597 ordered_query4167 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 38 62 51 13 93 3 14 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2608 ordered_query3430 mixed_map093
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) )) scalar063_02)

theorem coefficient_0818_2167 :
    rowColumnCheck integerGrams directData pair0818 2167 = true :=
  row_decoded_column integerGrams directData pair0818 pair2167 2167 pair_query2167.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0818 pair2167 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0818
    pair2167 13 38 52 61 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0818.permutations pair_query2167.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0818 pair2167 818 2167 65 2 2 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0818 pair_query2167 holo_map065
    holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 52 61 38 29 3 6 17 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0923 ordered_query4125 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 61 52 38 92 3 6 15 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0932 ordered_query3522 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 52 61 13 92 3 16 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2598 ordered_query4100
    mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 61 52 13 29 3 14 12 18 (-1) 1
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2607 ordered_query3497 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0818_2177 :
    rowColumnCheck integerGrams directData pair0818 2177 = true :=
  row_decoded_column integerGrams directData pair0818 pair2177 2177 pair_query2177.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0818 pair2177 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0818 pair2177 13 38 53 57 0 0 0 0 0 pair_query0818.permutations pair_query2177.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0818 pair2177 818 2177 65 2 2 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0818 pair_query2177 holo_map065 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 53
    57 38 25 2 4 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0924 ordered_query3857 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 57 53 38 88 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0928 ordered_query3589 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 53 57 13 88 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2599 ordered_query3832 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 57 53 13 25 2 21 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2603 ordered_query3564
    mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) )) scalar065_10)

theorem coefficient_0819_0238 :
    rowColumnCheck integerGrams directData pair0819 238 = true :=
  row_decoded_column integerGrams directData pair0819 pair0238 238 pair_query0238.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0819 pair0238 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0819 pair0238 13 39 3 43 0 0 0 0 0 pair_query0819.permutations pair_query0238.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0819 pair0238 819 238 193 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0819 pair_query0238 holo_map193 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 3
    43 39 200 2 18 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0874 ordered_query2920 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0518 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 43 3 39 9 2 4 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0914 ordered_query0240 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 3 43 13 9 2 18 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2616 ordered_query2894 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 43 3 13 200 2 5 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2656 ordered_query0214 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0149 (by decide +kernel) )) scalar065_10)

theorem coefficient_0819_0483 :
    rowColumnCheck integerGrams directData pair0819 483 = true :=
  row_decoded_column integerGrams directData pair0819 pair0483 483 pair_query0483.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0819 pair0483 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0819
    pair0483 13 39 7 42 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0819.permutations pair_query0483.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0819 pair0483 819 483 193 3 4 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0819 pair_query0483
    holo_map193 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 7 42 39 204 2 26 14 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0878 ordered_query2853 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0742 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    42 7 39 13 3 6 4 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0913 ordered_query0508 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 7 42 13 13 3 9 12 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2620
    ordered_query2827 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 42 7 13 204 2 5 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2655 ordered_query0482 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0163
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0819_0712 :
    rowColumnCheck integerGrams directData pair0819 712 = true :=
  row_decoded_column integerGrams directData pair0819 pair0712 712 pair_query0712.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0819 pair0712 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0819 pair0712 13 39 11 41 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0819.permutations
    pair_query0712.permutations (row_hnum_of_cached_queries integerGrams directData pair0819 pair0712 819 712 193 3 4 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0819
    pair_query0712 holo_map193 holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 11 41 39 140 2 26 14 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0882 ordered_query2786 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0742 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    41 11 39 77 3 6 4 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0912 ordered_query0776 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 11 41 13 77 3 9 12 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2624
    ordered_query2760 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 41 11 13 140 2 5 23 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2654 ordered_query0750 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0163
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0819_0766 :
    rowColumnCheck integerGrams directData pair0819 766 = true :=
  row_decoded_column integerGrams directData pair0819 pair0766 766 pair_query0766.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0819 pair0766 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0819 pair0766 13 39 12 40 0 0 0 0 0 pair_query0819.permutations pair_query0766.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0819 pair0766 819 766 193 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0819 pair_query0766 holo_map193 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    12 40 39 8 1 13 37 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0883 ordered_query2719 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0557 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 40 12 39 201 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0911 ordered_query0843 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 12 40 13 201 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2625 ordered_query2693 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 40 12 13 8 1 27 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2653 ordered_query0817 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1083 (by decide +kernel) )) scalar065_10)

theorem coefficient_0819_0819 :
    rowColumnCheck integerGrams directData pair0819 819 = true :=
  row_decoded_column integerGrams directData pair0819 pair0819 819 pair_query0819.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0819 pair0819 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0819
    pair0819 13 39 13 39 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0819.permutations pair_query0819.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0819 pair0819 819 819 193 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0819 pair_query0819 holo_map193
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 39 39 0 0 13 39 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0884 ordered_query2652 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0910 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 39
    13 39 193 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0910 ordered_query0910 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 13 39 13 193 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2626
    ordered_query2626 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 39 13 13 0 0 39 13 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2652 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2626 (by decide +kernel) )) scalar056_13)

theorem coefficient_0819_0871 :
    rowColumnCheck integerGrams directData pair0819 871 = true :=
  row_decoded_column integerGrams directData pair0819 pair0871 871 pair_query0871.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0819 pair0871 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0819
    pair0871 13 39 14 38 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0819.permutations pair_query0871.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0819 pair0871 819 871 193 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0819 pair_query0871
    holo_map193 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 14 38 39 128 1 33 37 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0885 ordered_query2585 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1357 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    38 14 39 65 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0909 ordered_query0977 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 14 38 13 65 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2627
    ordered_query2559 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 38 14 13 128 1 27 23 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2651 ordered_query0951 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1103
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0819_0922 :
    rowColumnCheck integerGrams directData pair0819 922 = true :=
  row_decoded_column integerGrams directData pair0819 pair0922 922 pair_query0922.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0819 pair0922 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0819 pair0922 13 39 15 37 0 0 0 0 0 pair_query0819.permutations pair_query0922.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0819 pair0922 819 922 193 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0819 pair_query0922 holo_map193 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    15 37 39 136 1 23 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0886 ordered_query2518 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0927 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 37 15 39 73 3 2 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0908 ordered_query1044 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 15 37 13 73 3 9 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2628 ordered_query2492 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 37 15 13 136 1 17 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2650 ordered_query1018
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0713 (by decide +kernel) )) scalar065_10)

theorem coefficient_0819_2138 :
    rowColumnCheck integerGrams directData pair0819 2138 = true :=
  row_decoded_column integerGrams directData pair0819 pair2138 2138 pair_query2138.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0819 pair2138 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0819 pair2138 13 39 50 63 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0819.permutations
    pair_query2138.permutations (row_hnum_of_cached_queries integerGrams directData pair0819 pair2138 819 2138 193 3 4 7 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0819
    pair_query2138 holo_map193 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 50 63 39 217 3 3 17 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0921 ordered_query4260 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 63 50 39 24 2 4 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0934 ordered_query3389
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 50 63 13 24 2 26 13 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2663 ordered_query4234 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0741 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 63 50 13 217 3 14 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
    ordered_query2676 ordered_query3363 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) )) scalar056_01)

theorem coefficient_0819_2180 :
    rowColumnCheck integerGrams directData pair0819 2180 = true :=
  row_decoded_column integerGrams directData pair0819 pair2180 2180 pair_query2180.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0819 pair2180 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0819
    pair2180 13 39 53 60 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0819.permutations pair_query2180.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0819 pair2180 819 2180 193 3 4 8 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0819 pair_query2180 holo_map193
    holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 53 60 39 25 2 4 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0924 ordered_query4059 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 60 53 39 216 3 3 15 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0931 ordered_query3590 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 53 60 13 216 3 16 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2666 ordered_query4033
    mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 60 53 13 25 2 22 13 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2673 ordered_query3564 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629 (by decide +kernel) )) scalar056_06)

theorem coefficient_0820_0174 :
    rowColumnCheck integerGrams directData pair0820 174 = true :=
  row_decoded_column integerGrams directData pair0820 pair0174 174 pair_query0174.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0820 pair0174 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0820 pair0174 13 40 2 43 0 0 0 0 0 pair_query0820.permutations pair_query0174.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0820 pair0174 820 174 201 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0820 pair_query0174 holo_map201 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 2
    43 40 192 2 19 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0873 ordered_query2921 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0546 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 43 2 40 9 2 4 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0914 ordered_query0174 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 2 43 13 9 2 19 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2682 ordered_query2894 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 43 2 13 192 2 5 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2723 ordered_query0147 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0148 (by decide +kernel) )) scalar065_10)

theorem coefficient_0820_0423 :
    rowColumnCheck integerGrams directData pair0820 423 = true :=
  row_decoded_column integerGrams directData pair0820 pair0423 423 pair_query0423.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0820 pair0423 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0820 pair0423 13 40 6 42 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0820.permutations
    pair_query0423.permutations (row_hnum_of_cached_queries integerGrams directData pair0820 pair0423 820 423 201 3 3 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0820
    pair_query0423 holo_map201 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 6 42 40 196 2 27 14 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0877 ordered_query2854 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0770 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    42 6 40 13 3 6 3 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0913 ordered_query0442 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 6 42 13 13 3 10 12 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2686
    ordered_query2827 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 42 6 13 196 2 5 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2722 ordered_query0415 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0162
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0820_0656 :
    rowColumnCheck integerGrams directData pair0820 656 = true :=
  row_decoded_column integerGrams directData pair0820 pair0656 656 pair_query0656.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0820 pair0656 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0820
    pair0656 13 40 10 41 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0820.permutations pair_query0656.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0820 pair0656 820 656 201 3 3 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0820 pair_query0656
    holo_map201 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 10 41 40 132 2 27 14 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0881 ordered_query2787 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0770 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    41 10 40 77 3 6 3 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0912 ordered_query0710 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 10 41 13 77 3 10 12 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2690
    ordered_query2760 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 41 10 13 132 2 5 22 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2721 ordered_query0683 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0162
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0820_0765 :
    rowColumnCheck integerGrams directData pair0820 765 = true :=
  row_decoded_column integerGrams directData pair0820 pair0765 765 pair_query0765.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0820 pair0765 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0820 pair0765 13 40 12 39 0 0 0 0 0 pair_query0820.permutations pair_query0765.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0820 pair0765 820 765 201 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0820 pair_query0765 holo_map201 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    12 39 40 8 1 13 27 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0883 ordered_query2653 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0547 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 39 12 40 193 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0910 ordered_query0844 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 12 39 13 193 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2692 ordered_query2626 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 39 12 13 8 1 37 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2719 ordered_query0817 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1483 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
