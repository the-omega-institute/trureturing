/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First010/Proofs/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First010/Proofs/ColumnBatches/Batch002.coefficient_0632_0463
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0632_0463 :
    rowColumnCheck integerGrams directData pair0632 463 = true :=
  row_decoded_column integerGrams directData pair0632 pair0463 463 pair_query0463.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0632 pair0463 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0632
    pair0463 10 17 7 22 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0632.permutations pair_query0463.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0632 pair0463 632 463 198 3 3 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0632 pair_query0463
    holo_map198 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 7 22 17 72 2 22 11 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0677 ordered_query1491 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    22 7 17 142 3 5 4 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0692 ordered_query0486 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 7 22 10 142 3 9 13 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1146
    ordered_query1484 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 22 7 10 72 2 2 27 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1161 ordered_query0479 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0083
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0632_0519 :
    rowColumnCheck integerGrams directData pair0632 519 = true :=
  row_decoded_column integerGrams directData pair0632 pair0519 519 pair_query0519.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0632 pair0519 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0632 pair0519 10 17 8 19 0 0 0 0 0 pair_query0632.permutations pair_query0519.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0632 pair0519 632 519 198 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0632 pair_query0519 holo_map198 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8
    19 17 136 1 12 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0678 ordered_query1290 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0514 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 19 8 17 78 3 3 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0689 ordered_query0553 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 8 19 10 78 3 8 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1147 ordered_query1283 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 19 8 10 136 1 24 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1158 ordered_query0546 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0962 (by decide +kernel) )) scalar065_10)

theorem coefficient_0632_0576 :
    rowColumnCheck integerGrams directData pair0632 576 = true :=
  row_decoded_column integerGrams directData pair0632 pair0576 576 pair_query0576.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0632 pair0576 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0632
    pair0576 10 17 9 18 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0632.permutations pair_query0576.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0632 pair0576 632 576 198 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0632 pair_query0576
    holo_map198 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9 18 17 128 1 22 24 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0679 ordered_query1223 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0904 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    18 9 17 70 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0688 ordered_query0620 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 9 18 10 70 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1148
    ordered_query1216 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 18 9 10 128 1 34 32 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1157 ordered_query0613 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1392
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0632_0632 :
    rowColumnCheck integerGrams directData pair0632 632 = true :=
  row_decoded_column integerGrams directData pair0632 pair0632 632 pair_query0632.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0632 pair0632 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0632
    pair0632 10 17 10 17 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0632.permutations pair_query0632.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0632 pair0632 632 632 198 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0632 pair_query0632 holo_map198
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 17 17 0 0 10 17 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0680 ordered_query1156 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0687 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 17
    10 17 198 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0687 ordered_query0687 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 10 17 10 198 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1149
    ordered_query1149 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 17 10 10 0 0 17 10 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1156 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1149 (by decide +kernel) )) scalar056_13)

theorem coefficient_0632_0687 :
    rowColumnCheck integerGrams directData pair0632 687 = true :=
  row_decoded_column integerGrams directData pair0632 pair0687 687 pair_query0687.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0632 pair0687 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0632 pair0687 10 17 11 16 0 0 0 0 0 pair_query0632.permutations pair_query0687.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0632 pair0687 632 687 198 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0632 pair_query0687 holo_map198 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    11 16 17 8 1 22 4 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0681 ordered_query1089 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0884 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 16 11 17 206 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0686 ordered_query0754 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 11 16 10 206 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1150 ordered_query1082 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 16 11 10 8 1 14 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1155 ordered_query0747 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0592 (by decide +kernel) )) scalar065_10)

theorem coefficient_0632_0905 :
    rowColumnCheck integerGrams directData pair0632 905 = true :=
  row_decoded_column integerGrams directData pair0632 pair0905 905 pair_query0905.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0632 pair0905 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0632 pair0905 10 17 15 20 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0632.permutations
    pair_query0905.permutations (row_hnum_of_cached_queries integerGrams directData pair0632 pair0905 632 905 198 3 3 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0632
    pair_query0905 holo_map198 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 15 20 17 12 2 22 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0685 ordered_query1357 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    20 15 17 202 3 5 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0690 ordered_query1022 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 15 20 10 202 3 9 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1154 ordered_query1350 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    20 15 10 12 2 2 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1159 ordered_query1015 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0083 (by decide +kernel) )) scalar056_02)

theorem coefficient_0632_1426 :
    rowColumnCheck integerGrams directData pair0632 1426 = true :=
  row_decoded_column integerGrams directData pair0632 pair1426 1426 pair_query1426.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0632 pair1426 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0632
    pair1426 10 17 26 35 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0632.permutations pair_query1426.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0632 pair1426 632 1426 198 3 3 7 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0632 pair_query1426 holo_map198
    holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 26 35 17 110 3 3 17 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0696 ordered_query2362 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 35 26 17 168 2 3 23 28 1
    1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0705 ordered_query1759 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 26 35 10 168 2 26 12 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1165
    ordered_query2355 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 35 26 10 110 3 14 10
    18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1174 ordered_query1752 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0632_1503 :
    rowColumnCheck integerGrams directData pair0632 1503 = true :=
  row_decoded_column integerGrams directData pair0632 pair1503 1503 pair_query1503.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0632 pair1503 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0632 pair1503 10 17 28 33 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0632.permutations
    pair_query1503.permutations (row_hnum_of_cached_queries integerGrams directData pair0632 pair1503 632 1503 198 3 3 8 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0632
    pair_query1503 holo_map198 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 28 33 17 170 2 3 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0698 ordered_query2228 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    33 28 17 108 3 3 15 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0703 ordered_query1893 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 28 33 10 108 3 16 10 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1167
    ordered_query2221 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 33 28 10 170 2 22 12 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1172 ordered_query1886 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0628
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0633_0021 :
    rowColumnCheck integerGrams directData pair0633 21 = true :=
  row_decoded_column integerGrams directData pair0633 pair0021 21 pair_query0021.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0633 pair0021 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0633 pair0021 10 18 0 21 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0633.permutations
    pair_query0021.permutations (row_hnum_of_cached_queries integerGrams directData pair0633 pair0021 633 21 70 2 3 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0633
    pair_query0021 holo_map070 holo_dim2 holo_nums2 entry_holo2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 0 21 18 204 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0670 ordered_query1425 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    21 0 18 138 2 3 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0691 ordered_query0018 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 0 21 10 138 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query1206
    ordered_query1417 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 21 0 10 204 2 2 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1227 ordered_query0010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0056
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0633_0280 :
    rowColumnCheck integerGrams directData pair0633 280 = true :=
  row_decoded_column integerGrams directData pair0633 pair0280 280 pair_query0280.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0633 pair0280 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0633 pair0280 10 18 4 22 0 0 0 0 0 pair_query0633.permutations pair_query0280.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0633 pair0280 633 280 70 2 3 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0633 pair_query0280 holo_map070 holo_dim2 holo_nums2 entry_holo2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 4
    22 18 200 2 21 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0674 ordered_query1492 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 22 4 18 142 3 5 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0692 ordered_query0286 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 4 22 10 142 3 8 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1210 ordered_query1484 mixed_map142 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 22 4 10 200 2 2 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1228 ordered_query0278 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0633_0516 :
    rowColumnCheck integerGrams directData pair0633 516 = true :=
  row_decoded_column integerGrams directData pair0633 pair0516 516 pair_query0516.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0633 pair0516 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0633 pair0516 10 18 8 16 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0633.permutations
    pair_query0516.permutations (row_hnum_of_cached_queries integerGrams directData pair0633 pair0516 633 516 70 2 3 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0633
    pair_query0516 holo_map070 holo_dim2 holo_nums2 entry_holo2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8 16 18 136 1 12 4 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0678 ordered_query1090 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0484 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    16 8 18 206 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0686 ordered_query0554 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 8 16 10 206 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1214
    ordered_query1082 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 16 8 10 136 1 14 2 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1222 ordered_query0546 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0562
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0633_0575 :
    rowColumnCheck integerGrams directData pair0633 575 = true :=
  row_decoded_column integerGrams directData pair0633 pair0575 575 pair_query0575.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0633 pair0575 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0633 pair0575 10 18 9 17 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0633.permutations
    pair_query0575.permutations (row_hnum_of_cached_queries integerGrams directData pair0633 pair0575 633 575 70 2 3 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0633
    pair_query0575 holo_map070 holo_dim2 holo_nums2 entry_holo2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9 17 18 128 1 22 34 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0679 ordered_query1157 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0914 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 17 9 18 198 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0687 ordered_query0621 mixed_map198
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 9 17 10 198 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1215 ordered_query1149 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 17 9 10 128 1 24 32 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1223 ordered_query0613 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0992 (by decide +kernel) )) scalar063_00)

theorem coefficient_0633_0633 :
    rowColumnCheck integerGrams directData pair0633 633 = true :=
  row_decoded_column integerGrams directData pair0633 pair0633 633 pair_query0633.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0633 pair0633 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0633
    pair0633 10 18 10 18 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0633.permutations pair_query0633.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0633 pair0633 633 633 70 2 3 3 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0633 pair_query0633 holo_map070 holo_dim2
    holo_nums2 entry_holo2_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 18 18 0 0 10 18 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0680
    ordered_query1224 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0688 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 18 10 18 70 2 3 3 28
    1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0688 ordered_query0688 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0087
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 10 18 10 70 2 12 12 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1216 ordered_query1216
    mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 18 10 10 0 0 18 10 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1224 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1216 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0633_0690 :
    rowColumnCheck integerGrams directData pair0633 690 = true :=
  row_decoded_column integerGrams directData pair0633 pair0690 690 pair_query0690.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0633 pair0690 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0633 pair0690 10 18 11 19 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0633.permutations
    pair_query0690.permutations (row_hnum_of_cached_queries integerGrams directData pair0633 pair0690 633 690 70 2 3 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0633
    pair_query0690 holo_map070 holo_dim2 holo_nums2 entry_holo2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 11 19 18 8 1 22 34 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0681 ordered_query1291 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0914 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    19 11 18 78 3 3 4 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0689 ordered_query0755 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 11 19 10 78 3 9 10 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1217
    ordered_query1283 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 19 11 10 8 1 24 32 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1225 ordered_query0747 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0992
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0633_0746 :
    rowColumnCheck integerGrams directData pair0633 746 = true :=
  row_decoded_column integerGrams directData pair0633 pair0746 746 pair_query0746.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0633 pair0746 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0633 pair0746 10 18 12 20 0 0 0 0 0 pair_query0633.permutations pair_query0746.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0633 pair0746 633 746 70 2 3 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0633 pair_query0746 holo_map070 holo_dim2 holo_nums2 entry_holo2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    12 20 18 140 2 21 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0682 ordered_query1358 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 20 12 18 202 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0690 ordered_query0822 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 12 20 10 202 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1218 ordered_query1350 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 20 12 10 140 2 2 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1226 ordered_query0814 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0633_1300 :
    rowColumnCheck integerGrams directData pair0633 1300 = true :=
  row_decoded_column integerGrams directData pair0633 pair1300 1300 pair_query1300.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0633 pair1300 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0633 pair1300 10 18 23 35 0 0 0 0 0 pair_query0633.permutations pair_query1300.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0633 pair1300 633 1300 70 2 3 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0633 pair_query1300 holo_map070 holo_dim2 holo_nums2 entry_holo2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 23
    35 18 238 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0693 ordered_query2363 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 35 23 18 168 2 3 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0705 ordered_query1559 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 23 35 10 168 2 25 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1229 ordered_query2355
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 35 23 10 238 3 14 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1241 ordered_query1551 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_0633_1467 :
    rowColumnCheck integerGrams directData pair0633 1467 = true :=
  row_decoded_column integerGrams directData pair0633 pair1467 1467 pair_query1467.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0633 pair1467 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0633
    pair1467 10 18 27 36 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0633.permutations pair_query1467.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0633 pair1467 633 1467 70 2 3 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0633 pair_query1467 holo_map070
    holo_dim2 holo_nums2 entry_holo2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 27 36 18 234 3 5 17 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0697 ordered_query2430 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 36 27 18 172 3 5 15 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0706 ordered_query1827 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0105
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 27 36 10 172 3 16 13 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1233 ordered_query2422
    mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 36 27 10 234 3 14 13 18 (-1) (-1)
    11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1242 ordered_query1819 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0633_1500 :
    rowColumnCheck integerGrams directData pair0633 1500 = true :=
  row_decoded_column integerGrams directData pair0633 pair1500 1500 pair_query1500.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0633 pair1500 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0633 pair1500 10 18 28 30 0 0 0 0 0 pair_query0633.permutations pair_query1500.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0633 pair1500 633 1500 70 2 3 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0633 pair_query1500 holo_map070 holo_dim2 holo_nums2 entry_holo2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 28
    30 18 170 2 3 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0698 ordered_query2028 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 30 28 18 236 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0700 ordered_query1894 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 28 30 10 236 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1234 ordered_query2020 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 30 28 10 170 2 21 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1236 ordered_query1886
    mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) )) scalar065_10)

theorem coefficient_0633_1542 :
    rowColumnCheck integerGrams directData pair0633 1542 = true :=
  row_decoded_column integerGrams directData pair0633 pair1542 1542 pair_query1542.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0633 pair1542 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0633 pair1542 10 18 29 34 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0633.permutations
    pair_query1542.permutations (row_hnum_of_cached_queries integerGrams directData pair0633 pair1542 633 1542 70 2 3 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0633
    pair_query1542 holo_map070 holo_dim2 holo_nums2 entry_holo2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 29 34 18 174 3 5 17 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0699 ordered_query2296 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    34 29 18 232 3 5 15 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0704 ordered_query1961 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 29 34 10 232 3 16 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1235 ordered_query2288 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    34 29 10 174 3 14 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1240 ordered_query1953 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0265 (by decide +kernel) )) scalar063_02)

theorem coefficient_0633_1955 :
    rowColumnCheck integerGrams directData pair0633 1955 = true :=
  row_decoded_column integerGrams directData pair0633 pair1955 1955 pair_query1955.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0633 pair1955 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0633 pair1955 10 18 42 44 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0633.permutations
    pair_query1955.permutations (row_hnum_of_cached_queries integerGrams directData pair0633 pair1955 633 1955 70 2 3 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0633
    pair_query1955 holo_map070 holo_dim2 holo_nums2 entry_holo2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 42 44 18 137 2 3 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0712 ordered_query2966 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    44 42 18 207 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0714 ordered_query2832 mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 42 44 10 207 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1248
    ordered_query2958 mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 44 42 10 137 2 5 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1250 ordered_query2824 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0152
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0633_2160 :
    rowColumnCheck integerGrams directData pair0633 2160 = true :=
  row_decoded_column integerGrams directData pair0633 pair2160 2160 pair_query2160.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0633 pair2160 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0633 pair2160 10 18 52 54 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0633.permutations
    pair_query2160.permutations (row_hnum_of_cached_queries integerGrams directData pair0633 pair2160 633 2160 70 2 3 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0633
    pair_query2160 holo_map070 holo_dim2 holo_nums2 entry_holo2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 52 54 18 153 2 3 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0722 ordered_query3636 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    54 52 18 223 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0724 ordered_query3502 mixed_map223 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 52 54 10 223 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1258
    ordered_query3628 mixed_map223 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 54 52 10 153 2 5 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1260 ordered_query3494 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0152
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0633_2265 :
    rowColumnCheck integerGrams directData pair0633 2265 = true :=
  row_decoded_column integerGrams directData pair0633 pair2265 2265 pair_query2265.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0633 pair2265 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0633 pair2265 10 18 62 64 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0633.permutations
    pair_query2265.permutations (row_hnum_of_cached_queries integerGrams directData pair0633 pair2265 633 2265 70 2 3 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0633
    pair_query2265 holo_map070 holo_dim2 holo_nums2 entry_holo2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 62 64 18 152 2 3 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0732 ordered_query4306 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0098 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 10 64 62 18 222 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0734 ordered_query4172 mixed_map222 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 62 64 10 222 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query1268 ordered_query4298 mixed_map222 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    64 62 10 152 2 5 12 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1270 ordered_query4164 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0152 (by decide +kernel) )) scalar063_05)

theorem coefficient_0634_0087 :
    rowColumnCheck integerGrams directData pair0634 87 = true :=
  row_decoded_column integerGrams directData pair0634 pair0087 87 pair_query0087.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0634 pair0087 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0634 pair0087 10 19 1 21 0 0 0 0 0 pair_query0634.permutations pair_query0087.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0634 pair0087 634 87 78 3 3 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0634 pair_query0087 holo_map078 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 1 21
    19 196 2 18 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0671 ordered_query1426 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 21 1 19 138 2 3 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0691 ordered_query0086 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 1 21 10 138 2 19 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1274 ordered_query1417 mixed_map138 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 21 1 10 196 2 2 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1294 ordered_query0077 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0065 (by decide +kernel) )) scalar065_10)

theorem coefficient_0634_0342 :
    rowColumnCheck integerGrams directData pair0634 342 = true :=
  row_decoded_column integerGrams directData pair0634 pair0342 342 pair_query0342.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0634 pair0342 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0634 pair0342 10 19 5 22 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0634.permutations
    pair_query0342.permutations (row_hnum_of_cached_queries integerGrams directData pair0634 pair0342 634 342 78 3 3 5 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0634
    pair_query0342 holo_map078 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 5 22 19 192 2 22 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0675 ordered_query1493 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    22 5 19 142 3 5 3 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0692 ordered_query0354 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 5 22 10 142 3 10 13 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1278
    ordered_query1484 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 22 5 10 192 2 2 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1295 ordered_query0345 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0083
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0634_0517 :
    rowColumnCheck integerGrams directData pair0634 517 = true :=
  row_decoded_column integerGrams directData pair0634 pair0517 517 pair_query0517.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0634 pair0517 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0634 pair0517 10 19 8 17 0 0 0 0 0 pair_query0634.permutations pair_query0517.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0634 pair0517 634 517 78 3 3 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0634 pair_query0517 holo_map078 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8 17
    19 136 1 12 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0678 ordered_query1158 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0504 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 17 8 19 198 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0687 ordered_query0555 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 8 17 10 198 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1281 ordered_query1149 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 17 8 10 136 1 34 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1290 ordered_query0546 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1362 (by decide +kernel) )) scalar065_10)

theorem coefficient_0634_0574 :
    rowColumnCheck integerGrams directData pair0634 574 = true :=
  row_decoded_column integerGrams directData pair0634 pair0574 574 pair_query0574.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0634 pair0574 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0634 pair0574 10 19 9 16 0 0 0 0 0 pair_query0634.permutations pair_query0574.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0634 pair0574 634 574 78 3 3 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0634 pair_query0574 holo_map078 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9 16
    19 128 1 22 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0679 ordered_query1091 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0884 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 16 9 19 206 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0686 ordered_query0622 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 9 16 10 206 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1282 ordered_query1082 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 16 9 10 128 1 14 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1289 ordered_query0613
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0592 (by decide +kernel) )) scalar065_10)

theorem coefficient_0634_0634 :
    rowColumnCheck integerGrams directData pair0634 634 = true :=
  row_decoded_column integerGrams directData pair0634 pair0634 634 pair_query0634.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0634 pair0634 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0634
    pair0634 10 19 10 19 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0634.permutations pair_query0634.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0634 pair0634 634 634 78 3 3 3 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0634 pair_query0634 holo_map078 holo_dim3
    holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 19 19 0 0 10 19 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0680
    ordered_query1292 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0689 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 19 10 19 78 3 3 3 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0689 ordered_query0689 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0057
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 10 19 10 78 3 10 10 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1283 ordered_query1283
    mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 19 10 10 0 0 19 10 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1292 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1283 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0634_0689 :
    rowColumnCheck integerGrams directData pair0634 689 = true :=
  row_decoded_column integerGrams directData pair0634 pair0689 689 pair_query0689.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0634 pair0689 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0634
    pair0689 10 19 11 18 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0634.permutations pair_query0689.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0634 pair0689 634 689 78 3 3 4 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0634 pair_query0689 holo_map078
    holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 11 18 19 8 1 22 24 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0681 ordered_query1225 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0904 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 18 11 19 70 2 3 4 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0688 ordered_query0756 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0088
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 11 18 10 70 2 13 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1284 ordered_query1216 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 18 11 10 8 1 34 32 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1291 ordered_query0747 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1392 (by decide +kernel) )) scalar036_01)

theorem coefficient_0634_0800 :
    rowColumnCheck integerGrams directData pair0634 800 = true :=
  row_decoded_column integerGrams directData pair0634 pair0800 800 pair_query0800.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0634 pair0800 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0634
    pair0800 10 19 13 20 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0634.permutations pair_query0800.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0634 pair0800 634 800 78 3 3 6 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0634 pair_query0800 holo_map078
    holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 13 20 19 132 2 22 11 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0683 ordered_query1359 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 20 13 19 202 3 5 3 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0690 ordered_query0890 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0093
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 13 20 10 202 3 10 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1286 ordered_query1350
    mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 20 13 10 132 2 2 27 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1293 ordered_query0881 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) )) scalar056_06)

theorem coefficient_0634_1343 :
    rowColumnCheck integerGrams directData pair0634 1343 = true :=
  row_decoded_column integerGrams directData pair0634 pair1343 1343 pair_query1343.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0634 pair1343 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0634 pair1343 10 19 24 35 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0634.permutations
    pair_query1343.permutations (row_hnum_of_cached_queries integerGrams directData pair0634 pair1343 634 1343 78 3 3 7 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0634
    pair_query1343 holo_map078 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 24 35 19 230 3 3 17 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0694 ordered_query2364 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 35 24 19 168 2 3 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0705 ordered_query1627
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 24 35 10 168 2 27 12 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1297 ordered_query2355 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0768 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 35 24 10 230 3 14 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
    ordered_query1308 ordered_query1618 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) )) scalar056_01)

theorem coefficient_0634_1501 :
    rowColumnCheck integerGrams directData pair0634 1501 = true :=
  row_decoded_column integerGrams directData pair0634 pair1501 1501 pair_query1501.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0634 pair1501 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0634
    pair1501 10 19 28 31 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0634.permutations pair_query1501.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0634 pair1501 634 1501 78 3 3 8 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0634 pair_query1501 holo_map078
    holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 28 31 19 170 2 3 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0698 ordered_query2096 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 31 28 19 228 3 3 15 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0701 ordered_query1895 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 28 31 10 228 3 16 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1301 ordered_query2087
    mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 31 28 10 170 2 23 12 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1304 ordered_query1886 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0656 (by decide +kernel) )) scalar056_06)

theorem coefficient_0635_0153 :
    rowColumnCheck integerGrams directData pair0635 153 = true :=
  row_decoded_column integerGrams directData pair0635 pair0153 153 pair_query0153.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0635 pair0153 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0635 pair0153 10 20 2 22 0 0 0 0 0 pair_query0635.permutations pair_query0153.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0635 pair0153 635 153 202 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0635 pair_query0153 holo_map202 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2
    22 20 68 1 12 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0672 ordered_query1494 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0514 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 22 2 20 142 3 5 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0692 ordered_query0154 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 2 22 10 142 3 11 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1342 ordered_query1484 mixed_map142 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 22 2 10 68 1 24 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1362 ordered_query0144 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0962 (by decide +kernel) )) scalar065_10)

theorem coefficient_0635_0402 :
    rowColumnCheck integerGrams directData pair0635 402 = true :=
  row_decoded_column integerGrams directData pair0635 pair0402 402 pair_query0402.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0635 pair0402 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0635
    pair0402 10 20 6 21 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0635.permutations pair_query0402.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0635 pair0402 635 402 202 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0635 pair_query0402
    holo_map202 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6 21 20 64 1 22 24 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0676 ordered_query1427 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0904 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    21 6 20 138 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0691 ordered_query0422 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 6 21 10 138 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1346
    ordered_query1417 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 21 6 10 64 1 34 32 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1361 ordered_query0412 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1392
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0635_0635 :
    rowColumnCheck integerGrams directData pair0635 635 = true :=
  row_decoded_column integerGrams directData pair0635 pair0635 635 pair_query0635.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0635 pair0635 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0635
    pair0635 10 20 10 20 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0635.permutations pair_query0635.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0635 pair0635 635 635 202 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0635 pair_query0635 holo_map202
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 20 20 0 0 10 20 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0680 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0690 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 20
    10 20 202 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0690 ordered_query0690 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 10 20 10 202 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1350
    ordered_query1350 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 10 10 0 0 20 10 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1360 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1350 (by decide +kernel) )) scalar056_13)

theorem coefficient_0635_0744 :
    rowColumnCheck integerGrams directData pair0635 744 = true :=
  row_decoded_column integerGrams directData pair0635 pair0744 744 pair_query0744.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0635 pair0744 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0635 pair0744 10 20 12 18 0 0 0 0 0 pair_query0635.permutations pair_query0744.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0635 pair0744 635 744 202 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0635 pair_query0744 holo_map202 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    12 18 20 140 2 21 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0682 ordered_query1226 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0590 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 18 12 20 70 2 3 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0688 ordered_query0824 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 12 18 10 70 2 18 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1352 ordered_query1216 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 18 12 10 140 2 11 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1358 ordered_query0814 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0332 (by decide +kernel) )) scalar065_10)

theorem coefficient_0635_0799 :
    rowColumnCheck integerGrams directData pair0635 799 = true :=
  row_decoded_column integerGrams directData pair0635 pair0799 799 pair_query0799.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0635 pair0799 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0635
    pair0799 10 20 13 19 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0635.permutations pair_query0799.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0635 pair0799 635 799 202 3 5 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0635 pair_query0799
    holo_map202 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 13 19 20 132 2 22 2 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0683 ordered_query1293 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0618 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    19 13 20 78 3 3 6 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0689 ordered_query0891 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 13 19 10 78 3 12 10 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1353
    ordered_query1283 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 19 13 10 132 2 11 27 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1359 ordered_query0881 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0335
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0635_0849 :
    rowColumnCheck integerGrams directData pair0635 849 = true :=
  row_decoded_column integerGrams directData pair0635 pair0849 849 pair_query0849.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0635 pair0849 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0635 pair0849 10 20 14 16 0 0 0 0 0 pair_query0635.permutations pair_query0849.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0635 pair0849 635 849 202 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0635 pair_query0849 holo_map202 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    14 16 20 4 1 22 4 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0684 ordered_query1092 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0884 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 16 14 20 206 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0686 ordered_query0958 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 14 16 10 206 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1354 ordered_query1082 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 16 14 10 4 1 14 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1356 ordered_query0948 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0592 (by decide +kernel) )) scalar065_10)

theorem coefficient_0635_0902 :
    rowColumnCheck integerGrams directData pair0635 902 = true :=
  row_decoded_column integerGrams directData pair0635 pair0902 902 pair_query0902.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0635 pair0902 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0635 pair0902 10 20 15 17 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0635.permutations
    pair_query0902.permutations (row_hnum_of_cached_queries integerGrams directData pair0635 pair0902 635 902 202 3 5 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0635
    pair_query0902 holo_map202 holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 15 17 20 12 2 22 2 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0685 ordered_query1159 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0618 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    17 15 20 198 3 3 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0687 ordered_query1025 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 15 17 10 198 3 12 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1355 ordered_query1149 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    17 15 10 12 2 11 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1357 ordered_query1015 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0335 (by decide +kernel) )) scalar056_02)

theorem coefficient_0635_1386 :
    rowColumnCheck integerGrams directData pair0635 1386 = true :=
  row_decoded_column integerGrams directData pair0635 pair1386 1386 pair_query1386.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0635 pair1386 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0635 pair1386 10 20 25 36 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0635.permutations
    pair_query1386.permutations (row_hnum_of_cached_queries integerGrams directData pair0635 pair1386 635 1386 202 3 5 7 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0635
    pair_query1386 holo_map202 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 25 36 20 102 2 3 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0695 ordered_query2432 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    36 25 20 172 3 5 14 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0706 ordered_query1695 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 25 36 10 172 3 17 13 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1365
    ordered_query2422 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 36 25 10 102 2 22 12 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1376 ordered_query1685 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0628
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0635_1540 :
    rowColumnCheck integerGrams directData pair0635 1540 = true :=
  row_decoded_column integerGrams directData pair0635 pair1540 1540 pair_query1540.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0635 pair1540 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0635
    pair1540 10 20 29 32 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0635.permutations pair_query1540.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0635 pair1540 635 1540 202 3 5 8 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0635 pair_query1540 holo_map202
    holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 29 32 20 174 3 5 16 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0699 ordered_query2164 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 32 29 20 100 2 3 23 28 1
    1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0702 ordered_query1963 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 29 32 10 100 2 26 12 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1369
    ordered_query2154 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 32 29 10 174 3 15 13
    18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1372 ordered_query1953 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0636_0018 :
    rowColumnCheck integerGrams directData pair0636 18 = true :=
  row_decoded_column integerGrams directData pair0636 pair0018 18 pair_query0018.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0636 pair0018 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0636 pair0018 10 21 0 18 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0636.permutations
    pair_query0018.permutations (row_hnum_of_cached_queries integerGrams directData pair0636 pair0018 636 18 138 2 3 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0636
    pair_query0018 holo_map138 holo_dim2 holo_nums2 entry_holo2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 0 18 21 204 2 17 2 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0670 ordered_query1227 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0478 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    18 0 21 70 2 3 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0688 ordered_query0021 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 0 18 10 70 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query1407
    ordered_query1216 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 18 0 10 204 2 11 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1425 ordered_query0010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0308
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0636_0085 :
    rowColumnCheck integerGrams directData pair0636 85 = true :=
  row_decoded_column integerGrams directData pair0636 pair0085 85 pair_query0085.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0636 pair0085 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0636 pair0085 10 21 1 19 0 0 0 0 0 pair_query0636.permutations pair_query0085.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0636 pair0085 636 85 138 2 3 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0636 pair_query0085 holo_map138 holo_dim2 holo_nums2 entry_holo2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 1
    19 21 196 2 18 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0671 ordered_query1294 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0506 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 19 1 21 78 3 3 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0689 ordered_query0088 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 1 19 10 78 3 11 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1408 ordered_query1283 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 19 1 10 196 2 11 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1426 ordered_query0077 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0317 (by decide +kernel) )) scalar065_10)

theorem coefficient_0636_0147 :
    rowColumnCheck integerGrams directData pair0636 147 = true :=
  row_decoded_column integerGrams directData pair0636 pair0147 147 pair_query0147.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0636 pair0147 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0636 pair0147 10 21 2 16 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0636.permutations
    pair_query0147.permutations (row_hnum_of_cached_queries integerGrams directData pair0636 pair0147 636 147 138 2 3 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0636
    pair_query0147 holo_map138 holo_dim2 holo_nums2 entry_holo2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2 16 21 68 1 12 4 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0672 ordered_query1093 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0484 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    16 2 21 206 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0686 ordered_query0155 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 2 16 10 206 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1409
    ordered_query1082 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 16 2 10 68 1 14 2 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1423 ordered_query0144 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0562
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0636_0212 :
    rowColumnCheck integerGrams directData pair0636 212 = true :=
  row_decoded_column integerGrams directData pair0636 pair0212 212 pair_query0212.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0636 pair0212 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0636 pair0212 10 21 3 17 0 0 0 0 0 pair_query0636.permutations pair_query0212.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0636 pair0212 636 212 138 2 3 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0636 pair_query0212 holo_map138 holo_dim2 holo_nums2 entry_holo2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    3 17 21 76 2 18 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0673 ordered_query1160 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0506 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 17 3 21 198 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0687 ordered_query0222 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 3 17 10 198 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1410 ordered_query1149 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 17 3 10 76 2 11 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1424 ordered_query0211 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0317 (by decide +kernel) )) scalar065_10)

theorem coefficient_0636_0401 :
    rowColumnCheck integerGrams directData pair0636 401 = true :=
  row_decoded_column integerGrams directData pair0636 pair0401 401 pair_query0401.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0636 pair0401 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0636 pair0401 10 21 6 20 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0636.permutations
    pair_query0401.permutations (row_hnum_of_cached_queries integerGrams directData pair0636 pair0401 636 401 138 2 3 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0636
    pair_query0401 holo_map138 holo_dim2 holo_nums2 entry_holo2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6 20 21 64 1 22 34 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0676 ordered_query1361 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0914 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 20 6 21 202 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0690 ordered_query0423 mixed_map202
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 6 20 10 202 3 12 13 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1413 ordered_query1350 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 20 6 10 64 1 24 32 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1427 ordered_query0412 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0992 (by decide +kernel) )) scalar063_00)

theorem coefficient_0636_0636 :
    rowColumnCheck integerGrams directData pair0636 636 = true :=
  row_decoded_column integerGrams directData pair0636 pair0636 636 pair_query0636.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0636 pair0636 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0636
    pair0636 10 21 10 21 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0636.permutations pair_query0636.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0636 pair0636 636 636 138 2 3 3 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0636 pair_query0636 holo_map138
    holo_dim2 holo_nums2 entry_holo2_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 21 21 0 0 10 21 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query0680 ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0691 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 21
    10 21 138 2 3 3 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0691 ordered_query0691 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 10 21 10 138 2 12 12 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1417
    ordered_query1417 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 10 10 0 0 21 10 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1428 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1417 (by decide +kernel) )) scalar063_06)

theorem coefficient_0636_0855 :
    rowColumnCheck integerGrams directData pair0636 855 = true :=
  row_decoded_column integerGrams directData pair0636 pair0855 855 pair_query0855.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0636 pair0855 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0636 pair0855 10 21 14 22 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0636.permutations
    pair_query0855.permutations (row_hnum_of_cached_queries integerGrams directData pair0636 pair0855 636 855 138 2 3 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0636
    pair_query0855 holo_map138 holo_dim2 holo_nums2 entry_holo2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 14 22 21 4 1 22 34 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0684 ordered_query1495 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0914 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    22 14 21 142 3 5 6 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0692 ordered_query0959 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 14 22 10 142 3 12 13 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1421
    ordered_query1484 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 22 14 10 4 1 24 32 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1429 ordered_query0948 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0992
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0636_1297 :
    rowColumnCheck integerGrams directData pair0636 1297 = true :=
  row_decoded_column integerGrams directData pair0636 pair1297 1297 pair_query1297.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0636 pair1297 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0636 pair1297 10 21 23 32 0 0 0 0 0 pair_query0636.permutations pair_query1297.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0636 pair1297 636 1297 138 2 3 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0636 pair_query1297 holo_map138 holo_dim2 holo_nums2 entry_holo2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    23 32 21 238 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0693 ordered_query2165 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 32 23 21 100 2 3 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0702 ordered_query1562 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 23 32 10 100 2 25 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1430 ordered_query2154
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 32 23 10 238 3 15 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1439 ordered_query1551 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_0636_1341 :
    rowColumnCheck integerGrams directData pair0636 1341 = true :=
  row_decoded_column integerGrams directData pair0636 pair1341 1341 pair_query1341.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0636 pair1341 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0636
    pair1341 10 21 24 33 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0636.permutations pair_query1341.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0636 pair1341 636 1341 138 2 3 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0636 pair_query1341 holo_map138
    holo_dim2 holo_nums2 entry_holo2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 24 33 21 230 3 3 16 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0694 ordered_query2232 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 33 24 21 108 3 3 14 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0703 ordered_query1629 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 24 33 10 108 3 17 10 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1431 ordered_query2221
    mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 33 24 10 230 3 15 10 18 (-1) (-1)
    11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1440 ordered_query1618 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0636_1380 :
    rowColumnCheck integerGrams directData pair0636 1380 = true :=
  row_decoded_column integerGrams directData pair0636 pair1380 1380 pair_query1380.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0636 pair1380 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0636 pair1380 10 21 25 30 0 0 0 0 0 pair_query0636.permutations pair_query1380.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0636 pair1380 636 1380 138 2 3 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0636 pair_query1380 holo_map138 holo_dim2 holo_nums2 entry_holo2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    25 30 21 102 2 3 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0695 ordered_query2031 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 30 25 21 236 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0700 ordered_query1696 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 25 30 10 236 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1432 ordered_query2020 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 30 25 10 102 2 21 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1437 ordered_query1685
    mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) )) scalar065_10)

theorem coefficient_0636_1422 :
    rowColumnCheck integerGrams directData pair0636 1422 = true :=
  row_decoded_column integerGrams directData pair0636 pair1422 1422 pair_query1422.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0636 pair1422 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0636 pair1422 10 21 26 31 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0636.permutations
    pair_query1422.permutations (row_hnum_of_cached_queries integerGrams directData pair0636 pair1422 636 1422 138 2 3 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0636
    pair_query1422 holo_map138 holo_dim2 holo_nums2 entry_holo2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 26 31 21 110 3 3 16 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0696 ordered_query2098 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    31 26 21 228 3 3 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0701 ordered_query1763 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 26 31 10 228 3 17 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1433 ordered_query2087 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    31 26 10 110 3 15 10 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1438 ordered_query1752 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0280 (by decide +kernel) )) scalar063_02)

theorem coefficient_0636_1877 :
    rowColumnCheck integerGrams directData pair0636 1877 = true :=
  row_decoded_column integerGrams directData pair0636 pair1877 1877 pair_query1877.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0636 pair1877 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0636 pair1877 10 21 39 44 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0636.permutations
    pair_query1877.permutations (row_hnum_of_cached_queries integerGrams directData pair0636 pair1877 636 1877 138 2 3 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0636
    pair_query1877 holo_map138 holo_dim2 holo_nums2 entry_holo2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 39 44 21 69 2 3 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0709 ordered_query2969 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    44 39 21 207 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0714 ordered_query2634 mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 39 44 10 207 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1446
    ordered_query2958 mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 44 39 10 69 2 5 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1451 ordered_query2623 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0152
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0636_2112 :
    rowColumnCheck integerGrams directData pair0636 2112 = true :=
  row_decoded_column integerGrams directData pair0636 pair2112 2112 pair_query2112.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0636 pair2112 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0636 pair2112 10 21 49 54 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0636.permutations
    pair_query2112.permutations (row_hnum_of_cached_queries integerGrams directData pair0636 pair2112 636 2112 138 2 3 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0636
    pair_query2112 holo_map138 holo_dim2 holo_nums2 entry_holo2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 49 54 21 85 2 3 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0719 ordered_query3639 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    54 49 21 223 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0724 ordered_query3304 mixed_map223 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 49 54 10 223 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1456
    ordered_query3628 mixed_map223 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 54 49 10 85 2 5 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1461 ordered_query3293 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0152
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0636_2247 :
    rowColumnCheck integerGrams directData pair0636 2247 = true :=
  row_decoded_column integerGrams directData pair0636 pair2247 2247 pair_query2247.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0636 pair2247 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0636 pair2247 10 21 59 64 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0636.permutations
    pair_query2247.permutations (row_hnum_of_cached_queries integerGrams directData pair0636 pair2247 636 2247 138 2 3 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0636
    pair_query2247 holo_map138 holo_dim2 holo_nums2 entry_holo2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 59 64 21 84 2 3 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0729 ordered_query4309 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0098 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 10 64 59 21 222 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0734 ordered_query3974 mixed_map222 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 59 64 10 222 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query1466 ordered_query4298 mixed_map222 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    64 59 10 84 2 5 12 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1471 ordered_query3963 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0152 (by decide +kernel) )) scalar063_05)

theorem coefficient_0637_0151 :
    rowColumnCheck integerGrams directData pair0637 151 = true :=
  row_decoded_column integerGrams directData pair0637 pair0151 151 pair_query0151.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0637 pair0151 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0637 pair0151 10 22 2 20 0 0 0 0 0 pair_query0637.permutations pair_query0151.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0637 pair0151 637 151 142 3 5 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0637 pair_query0151 holo_map142 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2 20
    22 68 1 12 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0672 ordered_query1362 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0504 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 20 2 22 202 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0690 ordered_query0156 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 2 20 10 202 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1476 ordered_query1350 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 20 2 10 68 1 34 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1494 ordered_query0144 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1362 (by decide +kernel) )) scalar065_10)

theorem coefficient_0637_0276 :
    rowColumnCheck integerGrams directData pair0637 276 = true :=
  row_decoded_column integerGrams directData pair0637 pair0276 276 pair_query0276.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0637 pair0276 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0637 pair0276 10 22 4 18 0 0 0 0 0 pair_query0637.permutations pair_query0276.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0637 pair0276 637 276 142 3 5 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0637 pair_query0276 holo_map142 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 4 18
    22 200 2 21 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0674 ordered_query1228 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0590 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 18 4 22 70 2 3 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0688 ordered_query0290 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 4 18 10 70 2 19 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1478 ordered_query1216 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 18 4 10 200 2 11 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1492 ordered_query0278
    mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0332 (by decide +kernel) )) scalar065_10)

theorem coefficient_0637_0339 :
    rowColumnCheck integerGrams directData pair0637 339 = true :=
  row_decoded_column integerGrams directData pair0637 pair0339 339 pair_query0339.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0637 pair0339 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0637 pair0339 10 22 5 19 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0637.permutations
    pair_query0339.permutations (row_hnum_of_cached_queries integerGrams directData pair0637 pair0339 637 339 142 3 5 3 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0637
    pair_query0339 holo_map142 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 5 19 22 192 2 22 2 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0675 ordered_query1295 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0618 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    19 5 22 78 3 3 5 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0689 ordered_query0357 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 5 19 10 78 3 13 10 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1479
    ordered_query1283 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 19 5 10 192 2 11 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1493 ordered_query0345 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0335
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0637_0397 :
    rowColumnCheck integerGrams directData pair0637 397 = true :=
  row_decoded_column integerGrams directData pair0637 pair0397 397 pair_query0397.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0637 pair0397 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0637 pair0397 10 22 6 16 0 0 0 0 0 pair_query0637.permutations pair_query0397.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0637 pair0397 637 397 142 3 5 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0637 pair_query0397 holo_map142 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6 16
    22 64 1 22 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0676 ordered_query1094 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0884 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 10 16 6 22 206 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0686 ordered_query0424 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0041
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 6 16 10 206 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1480 ordered_query1082 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 16 6 10 64 1 14 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1490 ordered_query0412 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0592 (by decide +kernel) )) scalar065_10)

theorem coefficient_0637_0458 :
    rowColumnCheck integerGrams directData pair0637 458 = true :=
  row_decoded_column integerGrams directData pair0637 pair0458 458 pair_query0458.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0637 pair0458 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0637
    pair0458 10 22 7 17 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0637.permutations pair_query0458.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0637 pair0458 637 458 142 3 5 4 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0637 pair_query0458 holo_map142
    holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 7 17 22 72 2 22 2 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0677 ordered_query1161 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0618 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 17 7 22 198 3 3 5 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0687 ordered_query0491 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0059
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 7 17 10 198 3 13 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1481 ordered_query1149
    mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 17 7 10 72 2 11 27 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1491 ordered_query0479 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0335 (by decide +kernel) )) scalar056_06)

theorem coefficient_0637_0637 :
    rowColumnCheck integerGrams directData pair0637 637 = true :=
  row_decoded_column integerGrams directData pair0637 pair0637 637 pair_query0637.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0637 pair0637 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0637
    pair0637 10 22 10 22 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0637.permutations pair_query0637.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0637 pair0637 637 637 142 3 5 5 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0637 pair_query0637 holo_map142 holo_dim3
    holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 22 22 0 0 10 22 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0680
    ordered_query1496 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0692 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 22 10 22 142 3 5 5 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0692 ordered_query0692 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0095
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 10 22 10 142 3 13 13 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1484 ordered_query1484
    mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 10 10 0 0 22 10 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1496 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1484 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0637_0854 :
    rowColumnCheck integerGrams directData pair0637 854 = true :=
  row_decoded_column integerGrams directData pair0637 pair0854 854 pair_query0854.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0637 pair0854 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0637
    pair0854 10 22 14 21 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0637.permutations pair_query0854.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0637 pair0854 637 854 142 3 5 6 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0637 pair_query0854 holo_map142
    holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 14 21 22 4 1 22 24 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0684 ordered_query1429 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0904 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 21 14 22 138 2 3 4 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0691 ordered_query0960 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0088
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 14 21 10 138 2 13 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1488 ordered_query1417
    mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 21 14 10 4 1 34 32 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1495 ordered_query0948 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1392 (by decide +kernel) )) scalar036_01)

theorem coefficient_0637_1384 :
    rowColumnCheck integerGrams directData pair0637 1384 = true :=
  row_decoded_column integerGrams directData pair0637 pair1384 1384 pair_query1384.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0637 pair1384 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0637
    pair1384 10 22 25 34 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0637.permutations pair_query1384.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0637 pair1384 637 1384 142 3 5 7 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0637 pair_query1384 holo_map142
    holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 25 34 22 102 2 3 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0695 ordered_query2300 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 34 25 22 232 3 5 14 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0704 ordered_query1697 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 25 34 10 232 3 17 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1499 ordered_query2288
    mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 34 25 10 102 2 23 12 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1508 ordered_query1685 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0656 (by decide +kernel) )) scalar056_06)

theorem coefficient_0637_1463 :
    rowColumnCheck integerGrams directData pair0637 1463 = true :=
  row_decoded_column integerGrams directData pair0637 pair1463 1463 pair_query1463.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0637 pair1463 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0637 pair1463 10 22 27 32 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0637.permutations
    pair_query1463.permutations (row_hnum_of_cached_queries integerGrams directData pair0637 pair1463 637 1463 142 3 5 8 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0637
    pair_query1463 holo_map142 holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 27 32 22 234 3 5 16 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0697 ordered_query2166 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 32 27 22 100 2 3 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0702 ordered_query1831
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 27 32 10 100 2 27 12 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1501 ordered_query2154 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0768 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 32 27 10 234 3 15 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
    ordered_query1506 ordered_query1819 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) )) scalar056_01)

theorem coefficient_0638_0159 :
    rowColumnCheck integerGrams directData pair0638 159 = true :=
  row_decoded_column integerGrams directData pair0638 pair0159 159 pair_query0159.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0638 pair0159 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0638
    pair0159 10 23 2 28 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0638.permutations pair_query0159.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0638 pair0159 638 159 238 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0638 pair_query0159 holo_map238
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2 28 23 68 1 12 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0672 ordered_query1899 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 28 2 23 170 2 3 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0698 ordered_query0157 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0085 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 23 2 28 10 170 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1543 ordered_query1886 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 28 2 10 68 1 5 2 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1569 ordered_query0144 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0202 (by decide +kernel) )) scalar036_02)

theorem coefficient_0638_0410 :
    rowColumnCheck integerGrams directData pair0638 410 = true :=
  row_decoded_column integerGrams directData pair0638 pair0410 410 pair_query0410.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0638 pair0410 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0638 pair0410 10 23 6 29 0 0 0 0 0 pair_query0638.permutations pair_query0410.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0638 pair0410 638 410 238 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0638 pair_query0410 holo_map238 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6
    29 23 64 1 22 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0676 ordered_query1966 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0895 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 29 6 23 174 3 5 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0699 ordered_query0425 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 6 29 10 174 3 7 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1547 ordered_query1953 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 29 6 10 64 1 5 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1570 ordered_query0412 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0232 (by decide +kernel) )) scalar065_10)

theorem coefficient_0638_0525 :
    rowColumnCheck integerGrams directData pair0638 525 = true :=
  row_decoded_column integerGrams directData pair0638 pair0525 525 pair_query0525.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0638 pair0525 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0638
    pair0525 10 23 8 25 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0638.permutations pair_query0525.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0638 pair0525 638 525 238 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0638 pair_query0525 holo_map238
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8 25 23 136 1 12 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0678 ordered_query1698 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 25 8 23 102 2 3 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0695 ordered_query0559 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0085 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 23 8 25 10 102 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1549 ordered_query1685 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 25 8 10 136 1 5 2 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1566 ordered_query0546 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0202 (by decide +kernel) )) scalar036_02)

theorem coefficient_0638_0584 :
    rowColumnCheck integerGrams directData pair0638 584 = true :=
  row_decoded_column integerGrams directData pair0638 pair0584 584 pair_query0584.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0638 pair0584 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0638 pair0584 10 23 9 26 0 0 0 0 0 pair_query0638.permutations pair_query0584.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0638 pair0584 638 584 238 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0638 pair_query0584 holo_map238 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9
    26 23 128 1 22 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0679 ordered_query1765 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0895 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 26 9 23 110 3 3 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0696 ordered_query0626 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 9 26 10 110 3 7 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1550 ordered_query1752 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 26 9 10 128 1 5 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1567 ordered_query0613 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0232 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
