/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/ColumnBatches/Batch004
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/ColumnBatches/Batch004.coefficient_0342_0342
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Entries005Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Entries005Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0342_0342 :
    rowColumnCheck integerGrams directData pair0342 342 = true :=
  row_decoded_column integerGrams directData pair0342 pair0342 342 pair_query0342.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0342 pair0342 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0342
    pair0342 5 22 5 22 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0342.permutations pair_query0342.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0342 pair0342 342 342 78 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0342 pair_query0342 holo_map078
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 22 22 0 0 5 22 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0340 ordered_query1496 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0357 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 22 5
    22 78 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0357 ordered_query0357 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 5 22 5 78 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1479
    ordered_query1479 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 5 5 0 0 22 5 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1496 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1479 (by decide +kernel) )) scalar056_13)

theorem coefficient_0342_0517 :
    rowColumnCheck integerGrams directData pair0342 517 = true :=
  row_decoded_column integerGrams directData pair0342 pair0517 517 pair_query0517.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0342 pair0517 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0342 pair0517 5 22 8 17 0 0 0 0 0 pair_query0342.permutations pair_query0517.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0342 pair0517 342 517 78 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0342 pair_query0517 holo_map078 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 8
    17 22 72 2 25 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0343 ordered_query1161 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0702 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 17 8 22 6 2 2 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0352 ordered_query0558 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 8 17 5 6 2 19 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1482 ordered_query1144 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 17 8 5 72 2 11 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1491 ordered_query0541 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0328 (by decide +kernel) )) scalar065_10)

theorem coefficient_0342_0574 :
    rowColumnCheck integerGrams directData pair0342 574 = true :=
  row_decoded_column integerGrams directData pair0342 pair0574 574 pair_query0574.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0342 pair0574 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0342 pair0574 5 22 9 16 0 0 0 0 0 pair_query0342.permutations pair_query0574.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0342 pair0574 342 574 78 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0342 pair_query0574 holo_map078 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 9
    16 22 64 1 31 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0344 ordered_query1094 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1244 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 16 9 22 14 3 2 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0351 ordered_query0625 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 9 16 5 14 3 13 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1483 ordered_query1077 mixed_map014 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 16 9 5 64 1 14 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1490 ordered_query0608 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0581 (by decide +kernel) )) scalar065_10)

theorem coefficient_0342_0634 :
    rowColumnCheck integerGrams directData pair0342 634 = true :=
  row_decoded_column integerGrams directData pair0342 pair0634 634 pair_query0634.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0342 pair0634 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0342 pair0634 5 22 10 19 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0342.permutations
    pair_query0634.permutations (row_hnum_of_cached_queries integerGrams directData pair0342 pair0634 342 634 78 3 5 3 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0342
    pair_query0634 holo_map078 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 10 19 22 192 2 27 2 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0345 ordered_query1295 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0758 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    19 10 22 142 3 3 5 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0354 ordered_query0692 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 10 19 5 142 3 13 10 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1484
    ordered_query1278 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 19 10 5 192 2 11 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1493 ordered_query0675 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0330
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0342_0689 :
    rowColumnCheck integerGrams directData pair0342 689 = true :=
  row_decoded_column integerGrams directData pair0342 pair0689 689 pair_query0689.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0342 pair0689 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0342
    pair0689 5 22 11 18 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0342.permutations pair_query0689.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0342 pair0689 342 689 78 3 5 4 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0342 pair_query0689 holo_map078
    holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 11 18 22 200 2 26 2 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0346 ordered_query1228 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0730 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 18 11 22 134 3 4 5 18 (-1)
    1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0353 ordered_query0759 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0077
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 11 18 5 134 3 13 9 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1485 ordered_query1211
    mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 18 11 5 200 2 11 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1492 ordered_query0742 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0331 (by decide +kernel) )) scalar056_06)

theorem coefficient_0342_0800 :
    rowColumnCheck integerGrams directData pair0342 800 = true :=
  row_decoded_column integerGrams directData pair0342 pair0800 800 pair_query0800.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0342 pair0800 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0342
    pair0800 5 22 13 20 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0342.permutations pair_query0800.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0342 pair0800 342 800 78 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0342 pair_query0800
    holo_map078 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 13 20 22 68 1 21 24 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0348 ordered_query1362 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0864 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    20 13 22 10 2 2 4 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0355 ordered_query0893 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 13 20 5 10 2 13 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1487
    ordered_query1345 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0375 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 20 13 5 68 1 34 31 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1494 ordered_query0876 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1391
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0342_1343 :
    rowColumnCheck integerGrams directData pair0342 1343 = true :=
  row_decoded_column integerGrams directData pair0342 pair1343 1343 pair_query1343.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0342 pair1343 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0342 pair1343 5 22 24 35 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0342.permutations
    pair_query1343.permutations (row_hnum_of_cached_queries integerGrams directData pair0342 pair1343 342 1343 78 3 5 7 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0342
    pair_query1343 holo_map078 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 24 35 22 38 2 2 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0359 ordered_query2367 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    35 24 22 104 3 6 14 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0370 ordered_query1630 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 24 35 5 104 3 17 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1498 ordered_query2350 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    35 24 5 38 2 23 11 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1509 ordered_query1613 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0655 (by decide +kernel) )) scalar056_02)

theorem coefficient_0342_1501 :
    rowColumnCheck integerGrams directData pair0342 1501 = true :=
  row_decoded_column integerGrams directData pair0342 pair1501 1501 pair_query1501.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0342 pair1501 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0342
    pair1501 5 22 28 31 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0342.permutations pair_query1501.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0342 pair1501 342 1501 78 3 5 8 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0342 pair_query1501 holo_map078
    holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 28 31 22 106 3 6 16 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0363 ordered_query2099 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 31 28 22 36 2 2 22 28 1
    (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0366 ordered_query1898 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 28 31 5 36 2 27 11 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1502
    ordered_query2082 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 31 28 5 106 3 15 12
    18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1505 ordered_query1881 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0343_0093 :
    rowColumnCheck integerGrams directData pair0343 93 = true :=
  row_decoded_column integerGrams directData pair0343 pair0093 93 pair_query0093.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0343 pair0093 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0343
    pair0093 5 23 1 27 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0343.permutations pair_query0093.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0343 pair0093 343 93 46 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0343 pair_query0093 holo_map046
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1 27 23 4 1 11 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0336 ordered_query1832 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0455 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 27 1 23 42 2 2 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0362 ordered_query0090 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0057 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 23 1 27 5 42 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1542 ordered_query1814 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 27 1 5 4 1 5 1 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1568 ordered_query0072 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0201 (by decide +kernel) )) scalar036_02)

theorem coefficient_0343_0282 :
    rowColumnCheck integerGrams directData pair0343 282 = true :=
  row_decoded_column integerGrams directData pair0343 pair0282 282 pair_query0282.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0343 pair0282 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0343
    pair0282 5 23 4 24 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0343.permutations pair_query0282.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0343 pair0282 343 282 46 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0343 pair_query0282 holo_map046
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 4 24 23 8 1 11 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0339 ordered_query1631 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0455 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 24 4 23 38 2 2 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0359 ordered_query0291 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0057 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 23 4 24 5 38 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1545 ordered_query1613 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 24 4 5 8 1 5 1 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1565 ordered_query0273 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0201 (by decide +kernel) )) scalar036_02)

theorem coefficient_0343_0343 :
    rowColumnCheck integerGrams directData pair0343 343 = true :=
  row_decoded_column integerGrams directData pair0343 pair0343 343 pair_query0343.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0343 pair0343 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0343 pair0343 5 23 5 23 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0343.permutations
    pair_query0343.permutations (row_hnum_of_cached_queries integerGrams directData pair0343 pair0343 343 343 46 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0343
    pair_query0343 holo_map046 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 23 23 0 0 5 23 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0340 ordered_query1564 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0358 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 23 5 23 46 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0358 ordered_query0358 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 5 23 5 46 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query1546 ordered_query1546 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23
    23 5 5 0 0 23 5 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1564 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1546 (by decide +kernel) )) scalar036_03)

theorem coefficient_0343_0407 :
    rowColumnCheck integerGrams directData pair0343 407 = true :=
  row_decoded_column integerGrams directData pair0343 pair0407 407 pair_query0407.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0343 pair0407 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0343 pair0407 5 23 6 26 0 0 0 0 0 pair_query0343.permutations pair_query0407.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0343 pair0407 343 407 46 3 2 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0343 pair_query0407 holo_map046 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 6 26
    23 128 1 31 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0341 ordered_query1765 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1255 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 26 6 23 174 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0361 ordered_query0425 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 6 26 5 174 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1547 ordered_query1747 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 26 6 5 128 1 5 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1567 ordered_query0407 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0221 (by decide +kernel) )) scalar065_10)

theorem coefficient_0343_0466 :
    rowColumnCheck integerGrams directData pair0343 466 = true :=
  row_decoded_column integerGrams directData pair0343 pair0466 466 pair_query0466.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0343 pair0466 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0343 pair0466 5 23 7 25 0 0 0 0 0 pair_query0343.permutations pair_query0466.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0343 pair0466 343 466 46 3 2 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0343 pair_query0466 holo_map046 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 7 25
    23 136 1 21 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0342 ordered_query1698 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0855 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 25 7 23 166 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0360 ordered_query0492 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 7 25 5 166 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1548 ordered_query1680 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 25 7 5 136 1 5 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1566 ordered_query0474 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0231 (by decide +kernel) )) scalar065_10)

theorem coefficient_0343_0587 :
    rowColumnCheck integerGrams directData pair0343 587 = true :=
  row_decoded_column integerGrams directData pair0343 pair0587 587 pair_query0587.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0343 pair0587 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0343 pair0587 5 23 9 29 0 0 0 0 0 pair_query0343.permutations pair_query0587.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0343 pair0587 343 587 46 3 2 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0343 pair_query0587 holo_map046 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 9 29
    23 64 1 31 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0344 ordered_query1966 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1255 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 29 9 23 110 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0364 ordered_query0626 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 9 29 5 110 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1550 ordered_query1948 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 29 9 5 64 1 5 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1570 ordered_query0608 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0221 (by decide +kernel) )) scalar065_10)

theorem coefficient_0343_0808 :
    rowColumnCheck integerGrams directData pair0343 808 = true :=
  row_decoded_column integerGrams directData pair0343 pair0808 808 pair_query0808.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0343 pair0808 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0343 pair0808 5 23 13 28 0 0 0 0 0 pair_query0343.permutations pair_query0808.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0343 pair0808 343 808 46 3 2 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0343 pair_query0808 holo_map046 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 13 28
    23 68 1 21 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0348 ordered_query1899 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0855 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 28 13 23 106 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0363 ordered_query0894 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 13 28 5 106 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1554 ordered_query1881 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 28 13 5 68 1 5 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1569 ordered_query0876 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0231 (by decide +kernel) )) scalar065_10)

theorem coefficient_0343_1020 :
    rowColumnCheck integerGrams directData pair0343 1020 = true :=
  row_decoded_column integerGrams directData pair0343 pair1020 1020 pair_query1020.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0343 pair1020 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0343 pair1020 5 23 17 34 0 0 0 0 0 pair_query0343.permutations pair_query1020.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0343 pair1020 343 1020 46 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0343 pair_query1020 holo_map046 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 17
    34 23 6 2 2 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0352 ordered_query2301 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0081 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 34 17 23 40 2 2 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0369 ordered_query1162 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 17 34 5 40 2 20 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1558 ordered_query2283 First066Data.first066_mixed_map040
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 34 17 5 6 2 20 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1575
    ordered_query1144 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) )) scalar065_10)

theorem coefficient_0343_1161 :
    rowColumnCheck integerGrams directData pair0343 1161 = true :=
  row_decoded_column integerGrams directData pair0343 pair1161 1161 pair_query1161.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0343 pair1161 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0343 pair1161 5 23 20 31 0 0 0 0 0 pair_query0343.permutations pair_query1161.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0343 pair1161 343 1161 46 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0343 pair_query1161 holo_map046 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 20
    31 23 10 2 2 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0355 ordered_query2100 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0081 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 31 20 23 36 2 2 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0366 ordered_query1363 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 20 31 5 36 2 20 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1561 ordered_query2082 First066Data.first066_mixed_map036
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 31 20 5 10 2 20 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1572
    ordered_query1345 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) )) scalar065_10)

theorem coefficient_0344_0027 :
    rowColumnCheck integerGrams directData pair0344 27 = true :=
  row_decoded_column integerGrams directData pair0344 pair0027 27 pair_query0027.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair0027 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0344 pair0027 5 24 0 27 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0344.permutations
    pair_query0027.permutations (row_hnum_of_cached_queries integerGrams directData pair0344 pair0027 344 27 38 2 2 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0344
    pair_query0027 holo_map038 holo_dim2 holo_nums2 entry_holo2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 0 27 24 12 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0335 ordered_query1833 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    27 0 24 42 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0362 ordered_query0024 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 0 27 5 42 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query1608
    ordered_query1814 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 27 0 5 12 2 3 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1635 ordered_query0005 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0084
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0344_0281 :
    rowColumnCheck integerGrams directData pair0344 281 = true :=
  row_decoded_column integerGrams directData pair0344 pair0281 281 pair_query0281.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair0281 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0344 pair0281 5 24 4 23 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0344.permutations
    pair_query0281.permutations (row_hnum_of_cached_queries integerGrams directData pair0344 pair0281 344 281 38 2 2 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0344
    pair_query0281 holo_map038 holo_dim2 holo_nums2 entry_holo2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 4 23 24 8 1 11 5 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0339 ordered_query1565 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0445 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    23 4 24 46 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0358 ordered_query0292 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 4 23 5 46 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1612
    ordered_query1546 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 23 4 5 8 1 15 1 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1631 ordered_query0273 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0601
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0344_0344 :
    rowColumnCheck integerGrams directData pair0344 344 = true :=
  row_decoded_column integerGrams directData pair0344 pair0344 344 pair_query0344.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair0344 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0344
    pair0344 5 24 5 24 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0344.permutations pair_query0344.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0344 pair0344 344 344 38 2 2 2 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0344 pair_query0344 holo_map038 holo_dim2
    holo_nums2 entry_holo2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 24 24 0 0 5 24 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0340
    ordered_query1632 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0359 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 24 5 24 38 2 2 2 28 1
    1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0359 ordered_query0359 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0058
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 5 24 5 38 2 11 11 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1613 ordered_query1613 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 24 5 5 0 0 24 5 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1632 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1613 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0344_0406 :
    rowColumnCheck integerGrams directData pair0344 406 = true :=
  row_decoded_column integerGrams directData pair0344 pair0406 406 pair_query0406.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair0406 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0344 pair0406 5 24 6 25 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0344.permutations
    pair_query0406.permutations (row_hnum_of_cached_queries integerGrams directData pair0344 pair0406 344 406 38 2 2 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0344
    pair_query0406 holo_map038 holo_dim2 holo_nums2 entry_holo2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 6 25 24 128 1 31 25 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0341 ordered_query1699 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1265 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 25 6 24 166 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0360 ordered_query0426 mixed_map166
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 6 25 5 166 3 10 9 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1614 ordered_query1680 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 24 25 6 5 128 1 35 21 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1633 ordered_query0407 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1421 (by decide +kernel) )) scalar063_00)

theorem coefficient_0344_0467 :
    rowColumnCheck integerGrams directData pair0344 467 = true :=
  row_decoded_column integerGrams directData pair0344 pair0467 467 pair_query0467.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair0467 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0344 pair0467 5 24 7 26 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0344.permutations
    pair_query0467.permutations (row_hnum_of_cached_queries integerGrams directData pair0344 pair0467 344 467 38 2 2 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0344
    pair_query0467 holo_map038 holo_dim2 holo_nums2 entry_holo2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 7 26 24 136 1 21 35 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0342 ordered_query1766 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0875 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 26 7 24 174 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0361 ordered_query0493 mixed_map174
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 7 26 5 174 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1615 ordered_query1747 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 24 26 7 5 136 1 25 31 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1634 ordered_query0474 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1031 (by decide +kernel) )) scalar063_00)

theorem coefficient_0344_0529 :
    rowColumnCheck integerGrams directData pair0344 529 = true :=
  row_decoded_column integerGrams directData pair0344 pair0529 529 pair_query0529.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair0529 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0344 pair0529 5 24 8 29 0 0 0 0 0 pair_query0344.permutations pair_query0529.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0344 pair0529 344 529 38 2 2 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0344 pair_query0529 holo_map038 holo_dim2 holo_nums2 entry_holo2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 8 29
    24 72 2 25 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0343 ordered_query1967 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 29 8 24 110 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0364 ordered_query0560 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 8 29 5 110 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1616 ordered_query1948 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 29 8 5 72 2 3 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1637 ordered_query0541 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0104 (by decide +kernel) )) scalar065_10)

theorem coefficient_0344_0754 :
    rowColumnCheck integerGrams directData pair0344 754 = true :=
  row_decoded_column integerGrams directData pair0344 pair0754 754 pair_query0754.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair0754 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0344 pair0754 5 24 12 28 0 0 0 0 0 pair_query0344.permutations pair_query0754.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0344 pair0754 344 754 38 2 2 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0344 pair_query0754 holo_map038 holo_dim2 holo_nums2 entry_holo2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 12 28
    24 76 2 21 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0347 ordered_query1900 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 28 12 24 106 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0363 ordered_query0828 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 12 28 5 106 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1620 ordered_query1881 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 28 12 5 76 2 3 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1636 ordered_query0809 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) )) scalar065_10)

theorem coefficient_0344_0970 :
    rowColumnCheck integerGrams directData pair0344 970 = true :=
  row_decoded_column integerGrams directData pair0344 pair0970 970 pair_query0970.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair0970 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0344 pair0970 5 24 16 34 0 0 0 0 0 pair_query0344.permutations pair_query0970.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0344 pair0970 344 970 38 2 2 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0344 pair_query0970 holo_map038 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    16 34 24 14 3 2 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0351 ordered_query2302 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 34 16 24 40 2 2 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0369 ordered_query1096 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 16 34 5 40 2 21 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1624 ordered_query2283
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 34 16 5 14 3 14 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1642 ordered_query1077 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_0344_1160 :
    rowColumnCheck integerGrams directData pair0344 1160 = true :=
  row_decoded_column integerGrams directData pair0344 pair1160 1160 pair_query1160.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair1160 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0344 pair1160 5 24 20 30 0 0 0 0 0 pair_query0344.permutations pair_query1160.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0344 pair1160 344 1160 38 2 2 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0344 pair_query1160 holo_map038 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    20 30 24 10 2 2 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0355 ordered_query2034 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 30 20 24 44 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0365 ordered_query1364 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 20 30 5 44 3 14 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1628 ordered_query2015 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 30 20 5 10 2 21 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1638 ordered_query1345 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) )) scalar065_10)

theorem coefficient_0344_1212 :
    rowColumnCheck integerGrams directData pair0344 1212 = true :=
  row_decoded_column integerGrams directData pair0344 pair1212 1212 pair_query1212.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair1212 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0344
    pair1212 5 24 21 36 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0344.permutations pair_query1212.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0344 pair1212 344 1212 38 2 2 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0344 pair_query1212 holo_map038
    holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 21 36 24 74 3 6 17 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0356 ordered_query2436 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 36 21 24 108 3 5 17 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0371 ordered_query1431 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 21 36 5 108 3 14 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1629 ordered_query2417
    mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 36 21 5 74 3 14 12 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1644 ordered_query1412 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) )) scalar063_01)

theorem coefficient_0344_1256 :
    rowColumnCheck integerGrams directData pair0344 1256 = true :=
  row_decoded_column integerGrams directData pair0344 pair1256 1256 pair_query1256.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair1256 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0344 pair1256 5 24 22 35 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0344.permutations
    pair_query1256.permutations (row_hnum_of_cached_queries integerGrams directData pair0344 pair1256 344 1256 38 2 2 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0344
    pair_query1256 holo_map038 holo_dim2 holo_nums2 entry_holo2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 22 35 24 78 3 5 17 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0357 ordered_query2369 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    35 22 24 104 3 6 17 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0370 ordered_query1498 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 22 35 5 104 3 14 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1630 ordered_query2350 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24
    35 22 5 78 3 14 13 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1643 ordered_query1479 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0265 (by decide +kernel) )) scalar063_02)

theorem coefficient_0344_1931 :
    rowColumnCheck integerGrams directData pair0344 1931 = true :=
  row_decoded_column integerGrams directData pair0344 pair1931 1931 pair_query1931.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair1931 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0344 pair1931 5 24 41 45 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0344.permutations
    pair_query1931.permutations (row_hnum_of_cached_queries integerGrams directData pair0344 pair1931 344 1931 38 2 2 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0344
    pair_query1931 holo_map038 holo_dim2 holo_nums2 entry_holo2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 41 45 24 9 2 2 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0376 ordered_query3039 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    45 41 24 47 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0380 ordered_query2771 mixed_map047 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 41 45 5 47 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1649
    ordered_query3020 mixed_map047 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 45 41 5 9 2 6 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1653 ordered_query2752 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0179
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0344_2146 :
    rowColumnCheck integerGrams directData pair0344 2146 = true :=
  row_decoded_column integerGrams directData pair0344 pair2146 2146 pair_query2146.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair2146 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0344 pair2146 5 24 51 55 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0344.permutations
    pair_query2146.permutations (row_hnum_of_cached_queries integerGrams directData pair0344 pair2146 344 2146 38 2 2 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0344
    pair_query2146 holo_map038 holo_dim2 holo_nums2 entry_holo2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 51 55 24 25 2 2 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0386 ordered_query3709 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    55 51 24 63 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0390 ordered_query3441 mixed_map063 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 51 55 5 63 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1659
    ordered_query3690 mixed_map063 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 55 51 5 25 2 6 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1663 ordered_query3422 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0179
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0344_2261 :
    rowColumnCheck integerGrams directData pair0344 2261 = true :=
  row_decoded_column integerGrams directData pair0344 pair2261 2261 pair_query2261.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair2261 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0344 pair2261 5 24 61 65 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0344.permutations
    pair_query2261.permutations (row_hnum_of_cached_queries integerGrams directData pair0344 pair2261 344 2261 38 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0344
    pair_query2261 holo_map038 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 61 65 24 24 2 2 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0396 ordered_query4379 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0071 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 65 61 24 62 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0400 ordered_query4111 mixed_map062 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 61 65 5 62 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query1669 ordered_query4360 mixed_map062 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24
    65 61 5 24 2 6 11 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1673 ordered_query4092 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0179 (by decide +kernel) )) scalar063_05)

theorem coefficient_0345_0222 :
    rowColumnCheck integerGrams directData pair0345 222 = true :=
  row_decoded_column integerGrams directData pair0345 pair0222 222 pair_query0222.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0345 pair0222 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0345 pair0222 5 25 3 27 0 0 0 0 0 pair_query0345.permutations pair_query0222.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0345 pair0222 345 222 166 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0345 pair_query0222 holo_map166 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 3
    27 25 140 2 18 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0338 ordered_query1834 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 27 3 25 42 2 2 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0362 ordered_query0226 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 3 27 5 42 2 18 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1678 ordered_query1814 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 27 3 5 140 2 3 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1702 ordered_query0206 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0093 (by decide +kernel) )) scalar065_10)

theorem coefficient_0345_0284 :
    rowColumnCheck integerGrams directData pair0345 284 = true :=
  row_decoded_column integerGrams directData pair0345 pair0284 284 pair_query0284.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0345 pair0284 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0345 pair0284 5 25 4 26 0 0 0 0 0 pair_query0345.permutations pair_query0284.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0345 pair0284 345 284 166 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0345 pair_query0284 holo_map166 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 4
    26 25 8 1 11 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0339 ordered_query1767 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0475 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 26 4 25 174 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0361 ordered_query0293 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0055
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 4 26 5 174 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1679 ordered_query1747 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 26 4 5 8 1 25 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1701 ordered_query0273 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1001 (by decide +kernel) )) scalar065_10)

theorem coefficient_0345_0345 :
    rowColumnCheck integerGrams directData pair0345 345 = true :=
  row_decoded_column integerGrams directData pair0345 pair0345 345 pair_query0345.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0345 pair0345 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0345
    pair0345 5 25 5 25 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0345.permutations pair_query0345.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0345 pair0345 345 345 166 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0345 pair_query0345 holo_map166
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 25 25 0 0 5 25 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0340 ordered_query1700 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0360 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 25 5
    25 166 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0360 ordered_query0360 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 5 25 5 166 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1680
    ordered_query1680 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 25 5 5 0 0 25 5 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1700 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1680 (by decide +kernel) )) scalar056_13)

theorem coefficient_0345_0405 :
    rowColumnCheck integerGrams directData pair0345 405 = true :=
  row_decoded_column integerGrams directData pair0345 pair0405 405 pair_query0405.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0345 pair0405 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0345
    pair0405 5 25 6 24 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0345.permutations pair_query0405.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0345 pair0405 345 405 166 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0345 pair_query0405
    holo_map166 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 6 24 25 128 1 31 35 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0341 ordered_query1633 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    24 6 25 38 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0359 ordered_query0427 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 6 24 5 38 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1681
    ordered_query1613 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 24 6 5 128 1 25 21 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1699 ordered_query0407 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1021
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0345_0464 :
    rowColumnCheck integerGrams directData pair0345 464 = true :=
  row_decoded_column integerGrams directData pair0345 pair0464 464 pair_query0464.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0345 pair0464 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0345 pair0464 5 25 7 23 0 0 0 0 0 pair_query0345.permutations pair_query0464.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0345 pair0464 345 464 166 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0345 pair_query0464 holo_map166 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 7
    23 25 136 1 21 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0342 ordered_query1566 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0845 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 23 7 25 46 3 2 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0358 ordered_query0494 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 7 23 5 46 3 9 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1682 ordered_query1546 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 23 7 5 136 1 15 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1698 ordered_query0474 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0631 (by decide +kernel) )) scalar065_10)

theorem coefficient_0345_0700 :
    rowColumnCheck integerGrams directData pair0345 700 = true :=
  row_decoded_column integerGrams directData pair0345 pair0700 700 pair_query0700.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0345 pair0700 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0345
    pair0700 5 25 11 29 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0345.permutations pair_query0700.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0345 pair0700 345 700 166 3 4 5 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0345 pair_query0700 holo_map166
    holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 11 29 25 200 2 26 12 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0346 ordered_query1968 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 29 11 25 110 3 5 4 18 (-1)
    1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0364 ordered_query0762 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0094
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 11 29 5 110 3 9 13 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1686 ordered_query1948
    mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 29 11 5 200 2 3 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1704 ordered_query0742 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0107 (by decide +kernel) )) scalar056_06)

theorem coefficient_0345_0913 :
    rowColumnCheck integerGrams directData pair0345 913 = true :=
  row_decoded_column integerGrams directData pair0345 pair0913 913 pair_query0913.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0345 pair0913 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0345 pair0913 5 25 15 28 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0345.permutations
    pair_query0913.permutations (row_hnum_of_cached_queries integerGrams directData pair0345 pair0913 345 913 166 3 4 6 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0345
    pair_query0913 holo_map166 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 15 28 25 204 2 22 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0350 ordered_query1901 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0628 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    28 15 25 106 3 6 4 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0363 ordered_query1030 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 15 28 5 106 3 9 12 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1690
    ordered_query1881 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 28 15 5 204 2 3 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1703 ordered_query1010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0111
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0345_1117 :
    rowColumnCheck integerGrams directData pair0345 1117 = true :=
  row_decoded_column integerGrams directData pair0345 pair1117 1117 pair_query1117.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0345 pair1117 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0345
    pair1117 5 25 19 34 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0345.permutations pair_query1117.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0345 pair1117 345 1117 166 3 4 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0345 pair_query1117
    holo_map166 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 19 34 25 142 3 3 17 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0354 ordered_query2303 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    34 19 25 40 2 2 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0369 ordered_query1298 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 19 34 5 40 2 22 11 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1694 ordered_query2283 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 25 34 19 5 142 3 14 10 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1709 ordered_query1278 mixed_map142 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) )) scalar056_05)

theorem coefficient_0345_1163 :
    rowColumnCheck integerGrams directData pair0345 1163 = true :=
  row_decoded_column integerGrams directData pair0345 pair1163 1163 pair_query1163.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0345 pair1163 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0345 pair1163 5 25 20 33 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0345.permutations
    pair_query1163.permutations (row_hnum_of_cached_queries integerGrams directData pair0345 pair1163 345 1163 166 3 4 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0345
    pair_query1163 holo_map166 holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 20 33 25 10 2 2 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0355 ordered_query2236 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    33 20 25 172 3 3 17 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0368 ordered_query1365 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 20 33 5 172 3 14 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1695 ordered_query2216 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25
    33 20 5 10 2 22 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1708 ordered_query1345 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0627 (by decide +kernel) )) scalar056_02)

theorem coefficient_0346_0158 :
    rowColumnCheck integerGrams directData pair0346 158 = true :=
  row_decoded_column integerGrams directData pair0346 pair0158 158 pair_query0158.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0346 pair0158 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0346 pair0158 5 26 2 27 0 0 0 0 0 pair_query0346.permutations pair_query0158.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0346 pair0158 346 158 174 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0346 pair_query0158 holo_map174 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 2
    27 26 132 2 19 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0337 ordered_query1835 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 27 2 26 42 2 2 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0362 ordered_query0160 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 2 27 5 42 2 19 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1744 ordered_query1814 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 27 2 5 132 2 3 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1769 ordered_query0139 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0092 (by decide +kernel) )) scalar065_10)

theorem coefficient_0346_0283 :
    rowColumnCheck integerGrams directData pair0346 283 = true :=
  row_decoded_column integerGrams directData pair0346 pair0283 283 pair_query0283.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0346 pair0283 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0346 pair0283 5 26 4 25 0 0 0 0 0 pair_query0346.permutations pair_query0283.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0346 pair0283 346 283 174 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0346 pair_query0283 holo_map174 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 4
    25 26 8 1 11 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0339 ordered_query1701 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0465 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 25 4 26 166 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0360 ordered_query0294 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0073
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 4 25 5 166 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1746 ordered_query1680 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 25 4 5 8 1 35 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1767 ordered_query0273 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1401 (by decide +kernel) )) scalar065_10)

theorem coefficient_0346_0346 :
    rowColumnCheck integerGrams directData pair0346 346 = true :=
  row_decoded_column integerGrams directData pair0346 pair0346 346 pair_query0346.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0346 pair0346 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0346
    pair0346 5 26 5 26 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0346.permutations pair_query0346.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0346 pair0346 346 346 174 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0346 pair_query0346 holo_map174
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 26 26 0 0 5 26 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0340 ordered_query1768 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0361 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 26 5
    26 174 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0361 ordered_query0361 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 5 26 5 174 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1747
    ordered_query1747 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 26 5 5 0 0 26 5 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1768 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1747 (by decide +kernel) )) scalar056_13)

theorem coefficient_0346_0404 :
    rowColumnCheck integerGrams directData pair0346 404 = true :=
  row_decoded_column integerGrams directData pair0346 pair0404 404 pair_query0404.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0346 pair0404 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0346 pair0404 5 26 6 23 0 0 0 0 0 pair_query0346.permutations pair_query0404.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0346 pair0404 346 404 174 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0346 pair_query0404 holo_map174 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 6
    23 26 128 1 31 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0341 ordered_query1567 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1245 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 23 6 26 46 3 2 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0358 ordered_query0428 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 6 23 5 46 3 10 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1748 ordered_query1546 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 23 6 5 128 1 15 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1765 ordered_query0407 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0621 (by decide +kernel) )) scalar065_10)

theorem coefficient_0346_0465 :
    rowColumnCheck integerGrams directData pair0346 465 = true :=
  row_decoded_column integerGrams directData pair0346 pair0465 465 pair_query0465.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0346 pair0465 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0346
    pair0465 5 26 7 24 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0346.permutations pair_query0465.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0346 pair0465 346 465 174 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0346 pair_query0465
    holo_map174 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 7 24 26 136 1 21 25 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0342 ordered_query1634 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0865 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    24 7 26 38 2 2 4 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0359 ordered_query0495 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 7 24 5 38 2 13 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1749
    ordered_query1613 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0375 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 24 7 5 136 1 35 31 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1766 ordered_query0474 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1431
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0346_0644 :
    rowColumnCheck integerGrams directData pair0346 644 = true :=
  row_decoded_column integerGrams directData pair0346 pair0644 644 pair_query0644.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0346 pair0644 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0346 pair0644 5 26 10 29 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0346.permutations
    pair_query0644.permutations (row_hnum_of_cached_queries integerGrams directData pair0346 pair0644 346 644 174 3 3 5 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0346
    pair_query0644 holo_map174 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 10 29 26 192 2 27 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0345 ordered_query1969 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0768 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    29 10 26 110 3 5 3 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0364 ordered_query0696 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 10 29 5 110 3 10 13 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1752
    ordered_query1948 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 29 10 5 192 2 3 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1771 ordered_query0675 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0106
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0346_0861 :
    rowColumnCheck integerGrams directData pair0346 861 = true :=
  row_decoded_column integerGrams directData pair0346 pair0861 861 pair_query0861.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0346 pair0861 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0346
    pair0861 5 26 14 28 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0346.permutations pair_query0861.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0346 pair0861 346 861 174 3 3 6 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0346 pair_query0861 holo_map174
    holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 14 28 26 196 2 23 12 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0349 ordered_query1902 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0656 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 28 14 26 106 3 6 3 18 (-1)
    1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0363 ordered_query0964 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0111
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 14 28 5 106 3 10 12 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1756 ordered_query1881
    mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 28 14 5 196 2 3 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1770 ordered_query0943 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0110 (by decide +kernel) )) scalar056_06)

theorem coefficient_0346_1069 :
    rowColumnCheck integerGrams directData pair0346 1069 = true :=
  row_decoded_column integerGrams directData pair0346 pair1069 1069 pair_query1069.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0346 pair1069 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0346 pair1069 5 26 18 34 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0346.permutations
    pair_query1069.permutations (row_hnum_of_cached_queries integerGrams directData pair0346 pair1069 346 1069 174 3 3 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0346
    pair_query1069 holo_map174 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 18 34 26 134 3 4 17 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0353 ordered_query2304 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    34 18 26 40 2 2 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0369 ordered_query1232 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 18 34 5 40 2 23 11 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1760 ordered_query2283 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0655 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 26 34 18 5 134 3 14 9 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1776 ordered_query1211 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) )) scalar056_01)

theorem coefficient_0346_1162 :
    rowColumnCheck integerGrams directData pair0346 1162 = true :=
  row_decoded_column integerGrams directData pair0346 pair1162 1162 pair_query1162.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0346 pair1162 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0346
    pair1162 5 26 20 32 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0346.permutations pair_query1162.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0346 pair1162 346 1162 174 3 3 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0346 pair_query1162
    holo_map174 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 20 32 26 10 2 2 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0355 ordered_query2170 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 32 20 26 164 3 4 17 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0367 ordered_query1366 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 20 32 5 164 3 14 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1762 ordered_query2149
    mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 32 20 5 10 2 23 11 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1774 ordered_query1345 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0655 (by decide +kernel) )) scalar056_06)

theorem coefficient_0347_0024 :
    rowColumnCheck integerGrams directData pair0347 24 = true :=
  row_decoded_column integerGrams directData pair0347 pair0024 24 pair_query0024.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0347 pair0024 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0347 pair0024 5 27 0 24 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0347.permutations
    pair_query0024.permutations (row_hnum_of_cached_queries integerGrams directData pair0347 pair0024 347 24 42 2 2 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0347
    pair_query0024 holo_map042 holo_dim2 holo_nums2 entry_holo2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 0 24 27 12 2 17 3 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0335 ordered_query1635 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0479 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    24 0 27 38 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0359 ordered_query0027 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 0 24 5 38 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query1809
    ordered_query1613 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 24 0 5 12 2 12 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1833 ordered_query0005 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0336
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0347_0089 :
    rowColumnCheck integerGrams directData pair0347 89 = true :=
  row_decoded_column integerGrams directData pair0347 pair0089 89 pair_query0089.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0347 pair0089 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0347 pair0089 5 27 1 23 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0347.permutations
    pair_query0089.permutations (row_hnum_of_cached_queries integerGrams directData pair0347 pair0089 347 89 42 2 2 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0347
    pair_query0089 holo_map042 holo_dim2 holo_nums2 entry_holo2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1 23 27 4 1 11 5 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0336 ordered_query1568 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0445 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    23 1 27 46 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0358 ordered_query0094 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 1 23 5 46 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1810
    ordered_query1546 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 23 1 5 4 1 15 1 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1832 ordered_query0072 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0601
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0347_0157 :
    rowColumnCheck integerGrams directData pair0347 157 = true :=
  row_decoded_column integerGrams directData pair0347 pair0157 157 pair_query0157.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0347 pair0157 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0347 pair0157 5 27 2 26 0 0 0 0 0 pair_query0347.permutations pair_query0157.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0347 pair0157 347 157 42 2 2 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0347 pair_query0157 holo_map042 holo_dim2 holo_nums2 entry_holo2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 2 26
    27 132 2 19 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0337 ordered_query1769 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0535 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 26 2 27 174 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0361 ordered_query0161 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 2 26 5 174 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1811 ordered_query1747 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 26 2 5 132 2 12 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1835 ordered_query0139 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0344 (by decide +kernel) )) scalar065_10)

theorem coefficient_0347_0220 :
    rowColumnCheck integerGrams directData pair0347 220 = true :=
  row_decoded_column integerGrams directData pair0347 pair0220 220 pair_query0220.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0347 pair0220 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0347 pair0220 5 27 3 25 0 0 0 0 0 pair_query0347.permutations pair_query0220.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0347 pair0220 347 220 42 2 2 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0347 pair_query0220 holo_map042 holo_dim2 holo_nums2 entry_holo2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 3 25
    27 140 2 18 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0338 ordered_query1702 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0507 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 25 3 27 166 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0360 ordered_query0228 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 3 25 5 166 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1812 ordered_query1680 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 25 3 5 140 2 12 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1834 ordered_query0206 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0345 (by decide +kernel) )) scalar065_10)

theorem coefficient_0347_0347 :
    rowColumnCheck integerGrams directData pair0347 347 = true :=
  row_decoded_column integerGrams directData pair0347 pair0347 347 pair_query0347.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0347 pair0347 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0347
    pair0347 5 27 5 27 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0347.permutations pair_query0347.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0347 pair0347 347 347 42 2 2 2 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0347 pair_query0347 holo_map042 holo_dim2
    holo_nums2 entry_holo2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 27 27 0 0 5 27 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0340
    ordered_query1836 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0362 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 27 5 27 42 2 2 2 28 1
    1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0362 ordered_query0362 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0058
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 5 27 5 42 2 11 11 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1814 ordered_query1814 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 27 5 5 0 0 27 5 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1836 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1814 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0347_0586 :
    rowColumnCheck integerGrams directData pair0347 586 = true :=
  row_decoded_column integerGrams directData pair0347 pair0586 586 pair_query0586.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0347 pair0586 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0347 pair0586 5 27 9 28 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0347.permutations
    pair_query0586.permutations (row_hnum_of_cached_queries integerGrams directData pair0347 pair0586 347 586 42 2 2 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0347
    pair_query0586 holo_map042 holo_dim2 holo_nums2 entry_holo2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 9 28 27 64 1 31 25 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0344 ordered_query1903 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1265 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 28 9 27 106 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0363 ordered_query0630 mixed_map106
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 9 28 5 106 3 13 12 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1818 ordered_query1881 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 28 9 5 64 1 35 21 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1837 ordered_query0608 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1421 (by decide +kernel) )) scalar063_00)

theorem coefficient_0347_0809 :
    rowColumnCheck integerGrams directData pair0347 809 = true :=
  row_decoded_column integerGrams directData pair0347 pair0809 809 pair_query0809.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0347 pair0809 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0347 pair0809 5 27 13 29 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0347.permutations
    pair_query0809.permutations (row_hnum_of_cached_queries integerGrams directData pair0347 pair0809 347 809 42 2 2 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0347
    pair_query0809 holo_map042 holo_dim2 holo_nums2 entry_holo2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 13 29 27 68 1 21 35 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0348 ordered_query1970 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0875 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 29 13 27 110 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0364 ordered_query0898 mixed_map110
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 13 29 5 110 3 12 13 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1822 ordered_query1948 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 29 13 5 68 1 25 31 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1838 ordered_query0876 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1031 (by decide +kernel) )) scalar063_00)

theorem coefficient_0347_0967 :
    rowColumnCheck integerGrams directData pair0347 967 = true :=
  row_decoded_column integerGrams directData pair0347 pair0967 967 pair_query0967.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0347 pair0967 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0347 pair0967 5 27 16 31 0 0 0 0 0 pair_query0347.permutations pair_query0967.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0347 pair0967 347 967 42 2 2 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0347 pair_query0967 holo_map042 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    16 31 27 14 3 2 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0351 ordered_query2104 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 31 16 27 36 2 2 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0366 ordered_query1099 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 16 31 5 36 2 21 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1825 ordered_query2082
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 31 16 5 14 3 15 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1840 ordered_query1077 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_0347_1016 :
    rowColumnCheck integerGrams directData pair0347 1016 = true :=
  row_decoded_column integerGrams directData pair0347 pair1016 1016 pair_query1016.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0347 pair1016 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0347 pair1016 5 27 17 30 0 0 0 0 0 pair_query0347.permutations pair_query1016.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0347 pair1016 347 1016 42 2 2 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0347 pair_query1016 holo_map042 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    17 30 27 6 2 2 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0352 ordered_query2037 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 30 17 27 44 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0365 ordered_query1166 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 17 30 5 44 3 15 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1826 ordered_query2015 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 30 17 5 6 2 21 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1839 ordered_query1144 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) )) scalar065_10)

theorem coefficient_0347_1068 :
    rowColumnCheck integerGrams directData pair0347 1068 = true :=
  row_decoded_column integerGrams directData pair0347 pair1068 1068 pair_query1068.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0347 pair1068 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0347
    pair1068 5 27 18 33 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0347.permutations pair_query1068.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0347 pair1068 347 1068 42 2 2 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0347 pair_query1068 holo_map042
    holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 18 33 27 134 3 4 16 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0353 ordered_query2238 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 33 18 27 172 3 3 16 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0368 ordered_query1233 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 18 33 5 172 3 15 10 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1827 ordered_query2216
    mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 33 18 5 134 3 15 9 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1842 ordered_query1211 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) )) scalar063_01)

theorem coefficient_0347_1115 :
    rowColumnCheck integerGrams directData pair0347 1115 = true :=
  row_decoded_column integerGrams directData pair0347 pair1115 1115 pair_query1115.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0347 pair1115 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0347 pair1115 5 27 19 32 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0347.permutations
    pair_query1115.permutations (row_hnum_of_cached_queries integerGrams directData pair0347 pair1115 347 1115 42 2 2 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0347
    pair_query1115 holo_map042 holo_dim2 holo_nums2 entry_holo2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 19 32 27 142 3 3 16 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0354 ordered_query2171 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    32 19 27 164 3 4 16 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0367 ordered_query1300 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 19 32 5 164 3 15 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1828 ordered_query2149 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    32 19 5 142 3 15 10 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1841 ordered_query1278 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0280 (by decide +kernel) )) scalar063_02)

theorem coefficient_0347_1850 :
    rowColumnCheck integerGrams directData pair0347 1850 = true :=
  row_decoded_column integerGrams directData pair0347 pair1850 1850 pair_query1850.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0347 pair1850 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0347 pair1850 5 27 38 45 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0347.permutations
    pair_query1850.permutations (row_hnum_of_cached_queries integerGrams directData pair0347 pair1850 347 1850 42 2 2 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0347
    pair_query1850 holo_map042 holo_dim2 holo_nums2 entry_holo2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 38 45 27 5 2 2 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0373 ordered_query3042 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    45 38 27 47 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0380 ordered_query2573 mixed_map047 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 38 45 5 47 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1847
    ordered_query3020 mixed_map047 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 45 38 5 5 2 6 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1854 ordered_query2551 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0179
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0347_2095 :
    rowColumnCheck integerGrams directData pair0347 2095 = true :=
  row_decoded_column integerGrams directData pair0347 pair2095 2095 pair_query2095.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0347 pair2095 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0347 pair2095 5 27 48 55 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0347.permutations
    pair_query2095.permutations (row_hnum_of_cached_queries integerGrams directData pair0347 pair2095 347 2095 42 2 2 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0347
    pair_query2095 holo_map042 holo_dim2 holo_nums2 entry_holo2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 48 55 27 21 2 2 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0383 ordered_query3712 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    55 48 27 63 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0390 ordered_query3243 mixed_map063 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 48 55 5 63 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1857
    ordered_query3690 mixed_map063 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 55 48 5 21 2 6 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1864 ordered_query3221 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0179
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0347_2240 :
    rowColumnCheck integerGrams directData pair0347 2240 = true :=
  row_decoded_column integerGrams directData pair0347 pair2240 2240 pair_query2240.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0347 pair2240 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0347 pair2240 5 27 58 65 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0347.permutations
    pair_query2240.permutations (row_hnum_of_cached_queries integerGrams directData pair0347 pair2240 347 2240 42 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0347
    pair_query2240 holo_map042 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 58 65 27 20 2 2 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0393 ordered_query4382 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0071 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 65 58 27 62 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0400 ordered_query3913 mixed_map062 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 58 65 5 62 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query1867 ordered_query4360 mixed_map062 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    65 58 5 20 2 6 11 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1874 ordered_query3891 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0179 (by decide +kernel) )) scalar063_05)

theorem coefficient_0348_0095 :
    rowColumnCheck integerGrams directData pair0348 95 = true :=
  row_decoded_column integerGrams directData pair0348 pair0095 95 pair_query0095.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0348 pair0095 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0348 pair0095 5 28 1 29 0 0 0 0 0 pair_query0348.permutations pair_query0095.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0348 pair0095 348 95 106 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0348 pair_query0095 holo_map106 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1
    29 28 4 1 11 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0336 ordered_query1971 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0475 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 29 1 28 110 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0364 ordered_query0095 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0090
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 1 29 5 110 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1877 ordered_query1948 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 29 1 5 4 1 25 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1905 ordered_query0072 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1001 (by decide +kernel) )) scalar065_10)

theorem coefficient_0348_0348 :
    rowColumnCheck integerGrams directData pair0348 348 = true :=
  row_decoded_column integerGrams directData pair0348 pair0348 348 pair_query0348.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0348 pair0348 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0348
    pair0348 5 28 5 28 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0348.permutations pair_query0348.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0348 pair0348 348 348 106 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0348 pair_query0348 holo_map106
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 28 28 0 0 5 28 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0340 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0363 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 28 5
    28 106 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0363 ordered_query0363 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 5 28 5 106 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1881
    ordered_query1881 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 5 5 0 0 28 5 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1904 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1881 (by decide +kernel) )) scalar056_13)

theorem coefficient_0348_0585 :
    rowColumnCheck integerGrams directData pair0348 585 = true :=
  row_decoded_column integerGrams directData pair0348 pair0585 585 pair_query0585.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0348 pair0585 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0348
    pair0585 5 28 9 27 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0348.permutations pair_query0585.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0348 pair0585 348 585 106 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0348 pair_query0585
    holo_map106 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 9 27 28 64 1 31 35 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0344 ordered_query1837 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    27 9 28 42 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0362 ordered_query0631 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 9 27 5 42 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1885
    ordered_query1814 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 27 9 5 64 1 25 21 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1903 ordered_query0608 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1021
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0348_0750 :
    rowColumnCheck integerGrams directData pair0348 750 = true :=
  row_decoded_column integerGrams directData pair0348 pair0750 750 pair_query0750.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0348 pair0750 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0348 pair0750 5 28 12 24 0 0 0 0 0 pair_query0348.permutations pair_query0750.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0348 pair0750 348 750 106 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0348 pair_query0750 holo_map106 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 12
    24 28 76 2 21 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0347 ordered_query1636 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0591 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 24 12 28 38 2 2 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0359 ordered_query0832 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 12 24 5 38 2 18 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1888 ordered_query1613 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 24 12 5 76 2 12 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1900 ordered_query0809 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0360 (by decide +kernel) )) scalar065_10)

theorem coefficient_0348_0803 :
    rowColumnCheck integerGrams directData pair0348 803 = true :=
  row_decoded_column integerGrams directData pair0348 pair0803 803 pair_query0803.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0348 pair0803 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0348 pair0803 5 28 13 23 0 0 0 0 0 pair_query0348.permutations pair_query0803.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0348 pair0803 348 803 106 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0348 pair_query0803 holo_map106 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 13
    23 28 68 1 21 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0348 ordered_query1569 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0845 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 23 13 28 46 3 2 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0358 ordered_query0899 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 13 23 5 46 3 12 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1889 ordered_query1546 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 23 13 5 68 1 15 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1899 ordered_query0876 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0631 (by decide +kernel) )) scalar065_10)

theorem coefficient_0348_0859 :
    rowColumnCheck integerGrams directData pair0348 859 = true :=
  row_decoded_column integerGrams directData pair0348 pair0859 859 pair_query0859.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0348 pair0859 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0348
    pair0859 5 28 14 26 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0348.permutations pair_query0859.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0348 pair0859 348 859 106 3 6 3 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0348 pair_query0859 holo_map106
    holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 14 26 28 196 2 23 3 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0349 ordered_query1770 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0647 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 26 14 28 174 3 3 6 18 (-1)
    1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0361 ordered_query0966 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0060
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 14 26 5 174 3 12 10 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1890 ordered_query1747
    mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 26 14 5 196 2 12 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1902 ordered_query0943 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0362 (by decide +kernel) )) scalar056_06)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
