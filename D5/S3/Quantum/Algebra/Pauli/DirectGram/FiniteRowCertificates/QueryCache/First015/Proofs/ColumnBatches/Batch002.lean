/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First015/Proofs/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First015/Proofs/ColumnBatches/Batch002.coefficient_0910_0585
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0910_0585 :
    rowColumnCheck integerGrams directData pair0910 585 = true :=
  row_decoded_column integerGrams directData pair0910 pair0585 585 pair_query0585.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0910 pair0585 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0910
    pair0585 15 25 9 27 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0910.permutations pair_query0585.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0910 pair0585 910 585 106 3 4 5 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0910 pair_query0585 holo_map106
    holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 9 27 25 140 2 27 12 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1014 ordered_query1834 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0768 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 27 9 25 230 3 6 4 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1032 ordered_query0628 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0112
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 9 27 15 230 3 9 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1684 ordered_query1824
    mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 27 9 15 140 2 3 22 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1702 ordered_query0618 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0106 (by decide +kernel) )) scalar056_06)

theorem coefficient_0910_0750 :
    rowColumnCheck integerGrams directData pair0910 750 = true :=
  row_decoded_column integerGrams directData pair0910 pair0750 750 pair_query0750.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0910 pair0750 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0910 pair0750 15 25 12 24 0 0 0 0 0 pair_query0910.permutations pair_query0750.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0910 pair0750 910 750 106 3 4 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0910 pair_query0750 holo_map106 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12
    24 25 128 1 13 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1017 ordered_query1633 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0555 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 24 12 25 234 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1029 ordered_query0829 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 12 24 15 234 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1687 ordered_query1623 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 24 12 15 128 1 25 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1699 ordered_query0819
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1003 (by decide +kernel) )) scalar065_10)

theorem coefficient_0910_0803 :
    rowColumnCheck integerGrams directData pair0910 803 = true :=
  row_decoded_column integerGrams directData pair0910 pair0803 803 pair_query0803.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0910 pair0803 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0910 pair0803 15 25 13 23 0 0 0 0 0 pair_query0910.permutations pair_query0803.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0910 pair0803 910 803 106 3 4 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0910 pair_query0803 holo_map106 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 13
    23 25 136 1 33 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1018 ordered_query1566 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1325 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 23 13 25 226 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1028 ordered_query0896 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 13 23 15 226 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1688 ordered_query1556 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 23 13 15 136 1 15 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1698 ordered_query0886
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0623 (by decide +kernel) )) scalar065_10)

theorem coefficient_0910_0859 :
    rowColumnCheck integerGrams directData pair0910 859 = true :=
  row_decoded_column integerGrams directData pair0910 pair0859 859 pair_query0859.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0910 pair0859 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0910
    pair0859 15 25 14 26 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0910.permutations pair_query0859.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0910 pair0859 910 859 106 3 4 3 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0910 pair_query0859 holo_map106
    holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 14 26 25 8 1 33 35 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query1019 ordered_query1767 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 26 14 25 98 2 4 3 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1031 ordered_query0963 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0115
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 14 26 15 98 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1689 ordered_query1757 mixed_map098
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 26 14 15 8 1 25 23 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1701 ordered_query0953 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1023 (by decide +kernel) )) scalar036_01)

theorem coefficient_0910_0910 :
    rowColumnCheck integerGrams directData pair0910 910 = true :=
  row_decoded_column integerGrams directData pair0910 pair0910 910 pair_query0910.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0910 pair0910 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0910
    pair0910 15 25 15 25 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0910.permutations pair_query0910.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0910 pair0910 910 910 106 3 4 4 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0910 pair_query0910 holo_map106 holo_dim3
    holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 25 25 0 0 15 25 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1020
    ordered_query1700 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 25 15 25 106 3 4 4 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1030 ordered_query1030 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0076
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 15 25 15 106 3 9 9 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1690 ordered_query1690
    mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 25 15 15 0 0 25 15 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1700 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1690 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0910_1022 :
    rowColumnCheck integerGrams directData pair0910 1022 = true :=
  row_decoded_column integerGrams directData pair0910 pair1022 1022 pair_query1022.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0910 pair1022 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0910 pair1022 15 25 17 36 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0910.permutations
    pair_query1022.permutations (row_hnum_of_cached_queries integerGrams directData pair0910 pair1022 910 1022 106 3 4 7 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0910
    pair_query1022 holo_map106 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 17 36 25 202 3 4 17 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1022 ordered_query2437 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    36 17 25 160 2 4 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1041 ordered_query1164 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 17 36 15 160 2 22 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1692 ordered_query2427 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 25 36 17 15 202 3 14 9 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1711 ordered_query1154 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) )) scalar056_01)

theorem coefficient_0910_1252 :
    rowColumnCheck integerGrams directData pair0910 1252 = true :=
  row_decoded_column integerGrams directData pair0910 pair1252 1252 pair_query1252.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0910 pair1252 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0910
    pair1252 15 25 22 31 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0910.permutations pair_query1252.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0910 pair1252 910 1252 106 3 4 8 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0910 pair_query1252 holo_map106
    holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 22 31 25 130 2 4 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1027 ordered_query2102 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 31 22 25 232 3 4 17 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1036 ordered_query1499 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 22 31 15 232 3 14 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1697 ordered_query2092
    mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 31 22 15 130 2 22 13 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1706 ordered_query1489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0911_0029 :
    rowColumnCheck integerGrams directData pair0911 29 = true :=
  row_decoded_column integerGrams directData pair0911 pair0029 29 pair_query0029.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0911 pair0029 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0911 pair0029 15 26 0 29 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0911.permutations
    pair_query0029.permutations (row_hnum_of_cached_queries integerGrams directData pair0911 pair0029 911 29 98 2 4 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0911
    pair_query0029 holo_map098 holo_dim2 holo_nums2 entry_holo2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 0 29 26 192 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query1005 ordered_query1969 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    29 0 26 162 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1034 ordered_query0026 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 0 29 15 162 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query1742
    ordered_query1958 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 29 0 15 192 2 3 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1771 ordered_query0015 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0084
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0911_0286 :
    rowColumnCheck integerGrams directData pair0911 286 = true :=
  row_decoded_column integerGrams directData pair0911 pair0286 286 pair_query0286.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0911 pair0286 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0911 pair0286 15 26 4 28 0 0 0 0 0 pair_query0911.permutations pair_query0286.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0911 pair0286 911 286 98 2 4 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0911 pair_query0286 holo_map098 holo_dim2 holo_nums2 entry_holo2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 4
    28 26 196 2 25 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1009 ordered_query1902 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 28 4 26 166 3 6 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1033 ordered_query0294 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 4 28 15 166 3 8 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1746 ordered_query1891 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 28 4 15 196 2 3 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1770 ordered_query0283 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0104 (by decide +kernel) )) scalar065_10)

theorem coefficient_0911_0527 :
    rowColumnCheck integerGrams directData pair0911 527 = true :=
  row_decoded_column integerGrams directData pair0911 pair0527 527 pair_query0527.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0911 pair0527 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0911 pair0527 15 26 8 27 0 0 0 0 0 pair_query0911.permutations pair_query0527.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0911 pair0527 911 527 98 2 4 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0911 pair_query0527 holo_map098 holo_dim2 holo_nums2 entry_holo2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 8
    27 26 132 2 25 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1013 ordered_query1835 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 27 8 26 230 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1032 ordered_query0562 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 8 27 15 230 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1750 ordered_query1824 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 27 8 15 132 2 3 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1769 ordered_query0551 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0104 (by decide +kernel) )) scalar065_10)

theorem coefficient_0911_0749 :
    rowColumnCheck integerGrams directData pair0911 749 = true :=
  row_decoded_column integerGrams directData pair0911 pair0749 749 pair_query0749.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0911 pair0749 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0911 pair0749 15 26 12 23 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0911.permutations
    pair_query0749.permutations (row_hnum_of_cached_queries integerGrams directData pair0911 pair0749 911 749 98 2 4 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0911
    pair_query0749 holo_map098 holo_dim2 holo_nums2 entry_holo2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12 23 26 128 1 13 5 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query1017 ordered_query1567 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0525 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    23 12 26 226 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1028 ordered_query0830 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 12 23 15 226 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1754
    ordered_query1556 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 23 12 15 128 1 15 3 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1765 ordered_query0819 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0603
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0911_0804 :
    rowColumnCheck integerGrams directData pair0911 804 = true :=
  row_decoded_column integerGrams directData pair0911 pair0804 804 pair_query0804.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0911 pair0804 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0911 pair0804 15 26 13 24 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0911.permutations
    pair_query0804.permutations (row_hnum_of_cached_queries integerGrams directData pair0911 pair0804 911 804 98 2 4 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0911
    pair_query0804 holo_map098 holo_dim2 holo_nums2 entry_holo2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 13 24 26 136 1 33 25 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1018 ordered_query1634 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1345 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 24 13 26 234 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1029 ordered_query0897 mixed_map234
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 13 24 15 234 3 10 9 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1755 ordered_query1623 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 26 24 13 15 136 1 35 23 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1766 ordered_query0886 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1423 (by decide +kernel) )) scalar063_00)

theorem coefficient_0911_0858 :
    rowColumnCheck integerGrams directData pair0911 858 = true :=
  row_decoded_column integerGrams directData pair0911 pair0858 858 pair_query0858.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0911 pair0858 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0911 pair0858 15 26 14 25 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0911.permutations
    pair_query0858.permutations (row_hnum_of_cached_queries integerGrams directData pair0911 pair0858 911 858 98 2 4 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0911
    pair_query0858 holo_map098 holo_dim2 holo_nums2 entry_holo2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 14 25 26 8 1 33 25 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query1019 ordered_query1701 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1345 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    25 14 26 106 3 4 3 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1030 ordered_query0964 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 14 25 15 106 3 10 9 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1756
    ordered_query1690 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 25 14 15 8 1 35 23 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1767 ordered_query0953 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1423
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0911_0911 :
    rowColumnCheck integerGrams directData pair0911 911 = true :=
  row_decoded_column integerGrams directData pair0911 pair0911 911 pair_query0911.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0911 pair0911 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0911
    pair0911 15 26 15 26 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0911.permutations pair_query0911.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0911 pair0911 911 911 98 2 4 4 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0911 pair_query0911 holo_map098 holo_dim2
    holo_nums2 entry_holo2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 26 26 0 0 15 26 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1020
    ordered_query1768 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 26 15 26 98 2 4 4 28
    1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1031 ordered_query1031 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0116
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 15 26 15 98 2 13 13 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1757 ordered_query1757
    mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0377 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 26 15 15 0 0 26 15 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1768 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1757 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0911_0972 :
    rowColumnCheck integerGrams directData pair0911 972 = true :=
  row_decoded_column integerGrams directData pair0911 pair0972 972 pair_query0972.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0911 pair0972 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0911 pair0972 15 26 16 36 0 0 0 0 0 pair_query0911.permutations pair_query0972.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0911 pair0972 911 972 98 2 4 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0911 pair_query0972 holo_map098 holo_dim2 holo_nums2 entry_holo2_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    16 36 26 194 3 2 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1021 ordered_query2438 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 36 16 26 160 2 4 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1041 ordered_query1098 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 16 36 15 160 2 21 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1758 ordered_query2427
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 36 16 15 194 3 14 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1778 ordered_query1087 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_0911_1165 :
    rowColumnCheck integerGrams directData pair0911 1165 = true :=
  row_decoded_column integerGrams directData pair0911 pair1165 1165 pair_query1165.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0911 pair1165 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0911
    pair1165 15 26 20 35 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0911.permutations pair_query1165.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0911 pair1165 911 1165 98 2 4 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0911 pair_query1165 holo_map098 holo_dim2
    holo_nums2 entry_holo2_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 20 35 26 198 3 6 17 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1025 ordered_query2371 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 35 20 26 164 3 6 17 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1040 ordered_query1366 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 20 35 15 164 3 14 12 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1762 ordered_query2360
    mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 35 20 15 198 3 14 12 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1777 ordered_query1355 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0911_1210 :
    rowColumnCheck integerGrams directData pair0911 1210 = true :=
  row_decoded_column integerGrams directData pair0911 pair1210 1210 pair_query1210.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0911 pair1210 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0911 pair1210 15 26 21 34 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0911.permutations
    pair_query1210.permutations (row_hnum_of_cached_queries integerGrams directData pair0911 pair1210 911 1210 98 2 4 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0911
    pair_query1210 holo_map098 holo_dim2 holo_nums2 entry_holo2_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 21 34 26 134 3 6 17 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1026 ordered_query2304 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    34 21 26 228 3 6 17 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1039 ordered_query1433 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 21 34 15 228 3 14 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1763 ordered_query2293 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26
    34 21 15 134 3 14 12 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1776 ordered_query1422 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0264 (by decide +kernel) )) scalar063_02)

theorem coefficient_0911_1251 :
    rowColumnCheck integerGrams directData pair0911 1251 = true :=
  row_decoded_column integerGrams directData pair0911 pair1251 1251 pair_query1251.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0911 pair1251 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0911 pair1251 15 26 22 30 0 0 0 0 0 pair_query0911.permutations pair_query1251.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0911 pair1251 911 1251 98 2 4 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0911 pair_query1251 holo_map098 holo_dim2 holo_nums2 entry_holo2_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    22 30 26 130 2 4 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1027 ordered_query2036 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 30 22 26 224 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1035 ordered_query1500 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 22 30 15 224 3 14 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1764 ordered_query2025 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 30 22 15 130 2 21 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1772 ordered_query1489 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) )) scalar065_10)

theorem coefficient_0911_1980 :
    rowColumnCheck integerGrams directData pair0911 1980 = true :=
  row_decoded_column integerGrams directData pair0911 pair1980 1980 pair_query1980.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0911 pair1980 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0911 pair1980 15 26 43 45 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0911.permutations
    pair_query1980.permutations (row_hnum_of_cached_queries integerGrams directData pair0911 pair1980 911 1980 98 2 4 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0911
    pair_query1980 holo_map098 holo_dim2 holo_nums2 entry_holo2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 43 45 26 129 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1048 ordered_query3041 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    45 43 26 227 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1050 ordered_query2907 mixed_map227 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 43 45 15 227 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1785
    ordered_query3030 mixed_map227 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 45 43 15 129 2 6 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1787 ordered_query2896 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0181
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0911_2175 :
    rowColumnCheck integerGrams directData pair0911 2175 = true :=
  row_decoded_column integerGrams directData pair0911 pair2175 2175 pair_query2175.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0911 pair2175 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0911 pair2175 15 26 53 55 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0911.permutations
    pair_query2175.permutations (row_hnum_of_cached_queries integerGrams directData pair0911 pair2175 911 2175 98 2 4 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0911
    pair_query2175 holo_map098 holo_dim2 holo_nums2 entry_holo2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 53 55 26 145 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1058 ordered_query3711 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    55 53 26 243 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1060 ordered_query3577 mixed_map243 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 53 55 15 243 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1795
    ordered_query3700 mixed_map243 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 55 53 15 145 2 6 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1797 ordered_query3566 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0181
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0911_2270 :
    rowColumnCheck integerGrams directData pair0911 2270 = true :=
  row_decoded_column integerGrams directData pair0911 pair2270 2270 pair_query2270.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0911 pair2270 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0911 pair2270 15 26 63 65 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0911.permutations
    pair_query2270.permutations (row_hnum_of_cached_queries integerGrams directData pair0911 pair2270 911 2270 98 2 4 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0911
    pair_query2270 holo_map098 holo_dim2 holo_nums2 entry_holo2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 63 65 26 144 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1068 ordered_query4381 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 15 65 63 26 242 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1070 ordered_query4247 mixed_map242 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 63 65 15 242 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query1805 ordered_query4370 mixed_map242 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26
    65 63 15 144 2 6 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1807 ordered_query4236 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0181 (by decide +kernel) )) scalar063_05)

theorem coefficient_0912_0223 :
    rowColumnCheck integerGrams directData pair0912 223 = true :=
  row_decoded_column integerGrams directData pair0912 pair0223 223 pair_query0223.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0912 pair0223 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0912 pair0223 15 27 3 28 0 0 0 0 0 pair_query0912.permutations pair_query0223.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0912 pair0223 912 223 230 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0912 pair_query0223 holo_map230 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3
    28 27 64 1 13 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1008 ordered_query1903 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0545 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 28 3 27 166 3 6 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1033 ordered_query0228 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 3 28 15 166 3 11 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1812 ordered_query1891 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 28 3 15 64 1 35 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1837 ordered_query0216 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1403 (by decide +kernel) )) scalar065_10)

theorem coefficient_0912_0470 :
    rowColumnCheck integerGrams directData pair0912 470 = true :=
  row_decoded_column integerGrams directData pair0912 pair0470 470 pair_query0470.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0912 pair0470 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0912
    pair0470 15 27 7 29 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0912.permutations pair_query0470.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0912 pair0470 912 470 230 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0912 pair_query0470
    holo_map230 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7 29 27 68 1 33 35 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1012 ordered_query1970 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    29 7 27 162 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1034 ordered_query0496 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 7 29 15 162 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1816
    ordered_query1958 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 29 7 15 68 1 25 23 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1838 ordered_query0484 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1023
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0912_0526 :
    rowColumnCheck integerGrams directData pair0912 526 = true :=
  row_decoded_column integerGrams directData pair0912 pair0526 526 pair_query0526.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0912 pair0526 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0912 pair0526 15 27 8 26 0 0 0 0 0 pair_query0912.permutations pair_query0526.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0912 pair0526 912 526 230 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0912 pair_query0526 holo_map230 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 8
    26 27 132 2 25 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1013 ordered_query1769 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0703 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 26 8 27 98 2 4 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1031 ordered_query0563 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 8 26 15 98 2 19 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1817 ordered_query1757 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 26 8 15 132 2 12 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1835 ordered_query0551 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0356 (by decide +kernel) )) scalar065_10)

theorem coefficient_0912_0583 :
    rowColumnCheck integerGrams directData pair0912 583 = true :=
  row_decoded_column integerGrams directData pair0912 pair0583 583 pair_query0583.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0912 pair0583 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0912
    pair0583 15 27 9 25 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0912.permutations pair_query0583.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0912 pair0583 912 583 230 3 6 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0912 pair_query0583
    holo_map230 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 9 25 27 140 2 27 3 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1014 ordered_query1702 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0759 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    25 9 27 106 3 4 5 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1030 ordered_query0630 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 9 25 15 106 3 13 9 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1818
    ordered_query1690 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 25 9 15 140 2 12 22 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1834 ordered_query0618 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0358
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0912_0639 :
    rowColumnCheck integerGrams directData pair0912 639 = true :=
  row_decoded_column integerGrams directData pair0912 pair0639 639 pair_query0639.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0912 pair0639 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0912 pair0639 15 27 10 24 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0912.permutations
    pair_query0639.permutations (row_hnum_of_cached_queries integerGrams directData pair0912 pair0639 912 639 230 3 6 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0912
    pair_query0639 holo_map230 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 10 24 27 12 2 27 3 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1015 ordered_query1635 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0759 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    24 10 27 234 3 4 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1029 ordered_query0697 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 10 24 15 234 3 13 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1819 ordered_query1623 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    24 10 15 12 2 12 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1833 ordered_query0685 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0358 (by decide +kernel) )) scalar056_02)

theorem coefficient_0912_0694 :
    rowColumnCheck integerGrams directData pair0912 694 = true :=
  row_decoded_column integerGrams directData pair0912 pair0694 694 pair_query0694.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0912 pair0694 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0912 pair0694 15 27 11 23 0 0 0 0 0 pair_query0912.permutations pair_query0694.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0912 pair0694 912 694 230 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0912 pair_query0694 holo_map230 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    11 23 27 4 1 33 5 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1016 ordered_query1568 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1325 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 23 11 27 226 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1028 ordered_query0764 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 11 23 15 226 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1820 ordered_query1556 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 23 11 15 4 1 15 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1832 ordered_query0752 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0623 (by decide +kernel) )) scalar065_10)

theorem coefficient_0912_0912 :
    rowColumnCheck integerGrams directData pair0912 912 = true :=
  row_decoded_column integerGrams directData pair0912 pair0912 912 pair_query0912.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0912 pair0912 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0912
    pair0912 15 27 15 27 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0912.permutations pair_query0912.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0912 pair0912 912 912 230 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0912 pair_query0912 holo_map230
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 27 27 0 0 15 27 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1020 ordered_query1836 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 27
    15 27 230 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1032 ordered_query1032 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 15 27 15 230 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1824
    ordered_query1824 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 27 15 15 0 0 27 15 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1836 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1824 (by decide +kernel) )) scalar056_13)

theorem coefficient_0912_1118 :
    rowColumnCheck integerGrams directData pair0912 1118 = true :=
  row_decoded_column integerGrams directData pair0912 pair1118 1118 pair_query1118.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0912 pair1118 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0912 pair1118 15 27 19 35 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0912.permutations
    pair_query1118.permutations (row_hnum_of_cached_queries integerGrams directData pair0912 pair1118 912 1118 230 3 6 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0912
    pair_query1118 holo_map230 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 19 35 27 66 2 4 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1024 ordered_query2372 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    35 19 27 164 3 6 16 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1040 ordered_query1300 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 19 35 15 164 3 15 12 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1828
    ordered_query2360 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 35 19 15 66 2 23 13 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1844 ordered_query1288 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0912_1209 :
    rowColumnCheck integerGrams directData pair0912 1209 = true :=
  row_decoded_column integerGrams directData pair0912 pair1209 1209 pair_query1209.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0912 pair1209 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0912
    pair1209 15 27 21 33 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0912.permutations pair_query1209.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0912 pair1209 912 1209 230 3 6 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0912 pair_query1209
    holo_map230 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 21 33 27 134 3 6 16 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query1026 ordered_query2238 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    33 21 27 96 2 4 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1038 ordered_query1434 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 21 33 15 96 2 23 13 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1830 ordered_query2226 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 27 33 21 15 134 3 15 12 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1842 ordered_query1422 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) )) scalar056_05)

theorem coefficient_0913_0222 :
    rowColumnCheck integerGrams directData pair0913 222 = true :=
  row_decoded_column integerGrams directData pair0913 pair0222 222 pair_query0222.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0913 pair0222 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0913 pair0222 15 28 3 27 0 0 0 0 0 pair_query0913.permutations pair_query0222.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0913 pair0222 913 222 166 3 6 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0913 pair_query0222 holo_map166 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3 27
    28 64 1 13 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1008 ordered_query1837 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0555 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 27 3 28 230 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1032 ordered_query0229 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 3 27 15 230 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1879 ordered_query1824 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 27 3 15 64 1 25 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1903 ordered_query0216 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1003 (by decide +kernel) )) scalar065_10)

theorem coefficient_0913_0284 :
    rowColumnCheck integerGrams directData pair0913 284 = true :=
  row_decoded_column integerGrams directData pair0913 pair0284 284 pair_query0284.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0913 pair0284 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0913 pair0284 15 28 4 26 0 0 0 0 0 pair_query0913.permutations pair_query0284.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0913 pair0284 913 284 166 3 6 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0913 pair_query0284 holo_map166 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 4 26
    28 196 2 25 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1009 ordered_query1770 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0703 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 26 4 28 98 2 4 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1031 ordered_query0296 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 4 26 15 98 2 18 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1880 ordered_query1757 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 26 4 15 196 2 12 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1902 ordered_query0283
    mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0356 (by decide +kernel) )) scalar065_10)

theorem coefficient_0913_0345 :
    rowColumnCheck integerGrams directData pair0913 345 = true :=
  row_decoded_column integerGrams directData pair0913 pair0345 345 pair_query0345.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0913 pair0345 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0913 pair0345 15 28 5 25 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0913.permutations
    pair_query0345.permutations (row_hnum_of_cached_queries integerGrams directData pair0913 pair0345 913 345 166 3 6 4 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0913
    pair_query0345 holo_map166 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 5 25 28 204 2 27 3 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1010 ordered_query1703 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0759 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    25 5 28 106 3 4 6 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1030 ordered_query0363 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 5 25 15 106 3 12 9 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1881
    ordered_query1690 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 25 5 15 204 2 12 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1901 ordered_query0350 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0358
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0913_0405 :
    rowColumnCheck integerGrams directData pair0913 405 = true :=
  row_decoded_column integerGrams directData pair0913 pair0405 405 pair_query0405.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0913 pair0405 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0913
    pair0405 15 28 6 24 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0913.permutations pair_query0405.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0913 pair0405 913 405 166 3 6 3 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0913 pair_query0405 holo_map166
    holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 6 24 28 76 2 27 3 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1011 ordered_query1636 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0759 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 24 6 28 234 3 4 6 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1029 ordered_query0430 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0078
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 6 24 15 234 3 12 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1882 ordered_query1623
    mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 24 6 15 76 2 12 22 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1900 ordered_query0417 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0358 (by decide +kernel) )) scalar056_06)

theorem coefficient_0913_0464 :
    rowColumnCheck integerGrams directData pair0913 464 = true :=
  row_decoded_column integerGrams directData pair0913 pair0464 464 pair_query0464.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0913 pair0464 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0913 pair0464 15 28 7 23 0 0 0 0 0 pair_query0913.permutations pair_query0464.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0913 pair0464 913 464 166 3 6 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0913 pair_query0464 holo_map166 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7 23
    28 68 1 33 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1012 ordered_query1569 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1325 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 15 23 7 28 226 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1028 ordered_query0497 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0042
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 7 23 15 226 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1883 ordered_query1556 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 23 7 15 68 1 15 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1899 ordered_query0484 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0623 (by decide +kernel) )) scalar065_10)

theorem coefficient_0913_0700 :
    rowColumnCheck integerGrams directData pair0913 700 = true :=
  row_decoded_column integerGrams directData pair0913 pair0700 700 pair_query0700.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0913 pair0700 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0913
    pair0700 15 28 11 29 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0913.permutations pair_query0700.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0913 pair0700 913 700 166 3 6 5 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0913 pair_query0700 holo_map166
    holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 11 29 28 4 1 33 35 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query1016 ordered_query1971 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 29 11 28 162 2 4 3 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1034 ordered_query0765 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0115
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 11 29 15 162 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1887 ordered_query1958
    mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 29 11 15 4 1 25 23 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1905 ordered_query0752 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1023 (by decide +kernel) )) scalar036_01)

theorem coefficient_0913_0913 :
    rowColumnCheck integerGrams directData pair0913 913 = true :=
  row_decoded_column integerGrams directData pair0913 pair0913 913 pair_query0913.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0913 pair0913 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0913
    pair0913 15 28 15 28 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0913.permutations pair_query0913.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0913 pair0913 913 913 166 3 6 6 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0913 pair_query0913 holo_map166 holo_dim3
    holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 28 28 0 0 15 28 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1020
    ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 28 15 28 166 3 6 6 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1033 ordered_query1033 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0114
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 15 28 15 166 3 12 12 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1891 ordered_query1891
    mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 15 15 0 0 28 15 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1904 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1891 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0913_1117 :
    rowColumnCheck integerGrams directData pair0913 1117 = true :=
  row_decoded_column integerGrams directData pair0913 pair1117 1117 pair_query1117.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0913 pair1117 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0913
    pair1117 15 28 19 34 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0913.permutations pair_query1117.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0913 pair1117 913 1117 166 3 6 7 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0913 pair_query1117 holo_map166
    holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 19 34 28 66 2 4 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1024 ordered_query2306 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 34 19 28 228 3 6 16 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1039 ordered_query1301 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 19 34 15 228 3 15 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1895 ordered_query2293
    mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 34 19 15 66 2 22 13 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1910 ordered_query1288 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629 (by decide +kernel) )) scalar056_06)

theorem coefficient_0913_1163 :
    rowColumnCheck integerGrams directData pair0913 1163 = true :=
  row_decoded_column integerGrams directData pair0913 pair1163 1163 pair_query1163.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0913 pair1163 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0913 pair1163 15 28 20 33 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0913.permutations
    pair_query1163.permutations (row_hnum_of_cached_queries integerGrams directData pair0913 pair1163 913 1163 166 3 6 8 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0913
    pair_query1163 holo_map166 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 20 33 28 198 3 6 16 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1025 ordered_query2239 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    33 20 28 96 2 4 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1038 ordered_query1368 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 20 33 15 96 2 22 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1896 ordered_query2226 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 28 33 20 15 198 3 15 12 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1909 ordered_query1355 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) )) scalar056_01)

theorem coefficient_0914_0026 :
    rowColumnCheck integerGrams directData pair0914 26 = true :=
  row_decoded_column integerGrams directData pair0914 pair0026 26 pair_query0026.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0914 pair0026 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0914 pair0026 15 29 0 26 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0914.permutations
    pair_query0026.permutations (row_hnum_of_cached_queries integerGrams directData pair0914 pair0026 914 26 162 2 4 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0914
    pair_query0026 holo_map162 holo_dim2 holo_nums2 entry_holo2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 0 26 29 192 2 17 3 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query1005 ordered_query1771 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0479 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    26 0 29 98 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1031 ordered_query0029 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 0 26 15 98 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query1943
    ordered_query1757 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 26 0 15 192 2 12 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1969 ordered_query0015 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0336
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0914_0091 :
    rowColumnCheck integerGrams directData pair0914 91 = true :=
  row_decoded_column integerGrams directData pair0914 pair0091 91 pair_query0091.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0914 pair0091 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0914 pair0091 15 29 1 25 0 0 0 0 0 pair_query0914.permutations pair_query0091.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0914 pair0091 914 91 162 2 4 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0914 pair_query0091 holo_map162 holo_dim2 holo_nums2 entry_holo2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 1
    25 29 200 2 19 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1006 ordered_query1704 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0535 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 25 1 29 106 3 4 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1030 ordered_query0096 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 1 25 15 106 3 11 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1944 ordered_query1690 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 25 1 15 200 2 12 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1968 ordered_query0082 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0344 (by decide +kernel) )) scalar065_10)

theorem coefficient_0914_0155 :
    rowColumnCheck integerGrams directData pair0914 155 = true :=
  row_decoded_column integerGrams directData pair0914 pair0155 155 pair_query0155.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0914 pair0155 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0914 pair0155 15 29 2 24 0 0 0 0 0 pair_query0914.permutations pair_query0155.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0914 pair0155 914 155 162 2 4 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0914 pair_query0155 holo_map162 holo_dim2 holo_nums2 entry_holo2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    2 24 29 72 2 19 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1007 ordered_query1637 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0535 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 24 2 29 234 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1029 ordered_query0163 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 2 24 15 234 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1945 ordered_query1623 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 24 2 15 72 2 12 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1967 ordered_query0149 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0344 (by decide +kernel) )) scalar065_10)

theorem coefficient_0914_0218 :
    rowColumnCheck integerGrams directData pair0914 218 = true :=
  row_decoded_column integerGrams directData pair0914 pair0218 218 pair_query0218.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0914 pair0218 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0914 pair0218 15 29 3 23 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0914.permutations
    pair_query0218.permutations (row_hnum_of_cached_queries integerGrams directData pair0914 pair0218 914 218 162 2 4 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0914
    pair_query0218 holo_map162 holo_dim2 holo_nums2 entry_holo2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3 23 29 64 1 13 5 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query1008 ordered_query1570 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0525 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    23 3 29 226 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1028 ordered_query0230 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 3 23 15 226 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1946
    ordered_query1556 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 23 3 15 64 1 15 3 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1966 ordered_query0216 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0603
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0914_0468 :
    rowColumnCheck integerGrams directData pair0914 468 = true :=
  row_decoded_column integerGrams directData pair0914 pair0468 468 pair_query0468.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0914 pair0468 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0914 pair0468 15 29 7 27 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0914.permutations
    pair_query0468.permutations (row_hnum_of_cached_queries integerGrams directData pair0914 pair0468 914 468 162 2 4 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0914
    pair_query0468 holo_map162 holo_dim2 holo_nums2 entry_holo2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7 27 29 68 1 33 25 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1012 ordered_query1838 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1345 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 27 7 29 230 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1032 ordered_query0498 mixed_map230
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 7 27 15 230 3 13 12 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1950 ordered_query1824 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 27 7 15 68 1 35 23 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1970 ordered_query0484 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1423 (by decide +kernel) )) scalar063_00)

theorem coefficient_0914_0699 :
    rowColumnCheck integerGrams directData pair0914 699 = true :=
  row_decoded_column integerGrams directData pair0914 pair0699 699 pair_query0699.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0914 pair0699 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0914 pair0699 15 29 11 28 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0914.permutations
    pair_query0699.permutations (row_hnum_of_cached_queries integerGrams directData pair0914 pair0699 914 699 162 2 4 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0914
    pair_query0699 holo_map162 holo_dim2 holo_nums2 entry_holo2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 11 28 29 4 1 33 25 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query1016 ordered_query1905 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1345 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    28 11 29 166 3 6 5 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1033 ordered_query0766 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 11 28 15 166 3 13 12 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1954
    ordered_query1891 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 28 11 15 4 1 35 23 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1971 ordered_query0752 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1423
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0914_0914 :
    rowColumnCheck integerGrams directData pair0914 914 = true :=
  row_decoded_column integerGrams directData pair0914 pair0914 914 pair_query0914.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0914 pair0914 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0914
    pair0914 15 29 15 29 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0914.permutations pair_query0914.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0914 pair0914 914 914 162 2 4 4 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0914 pair_query0914 holo_map162
    holo_dim2 holo_nums2 entry_holo2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 29 29 0 0 15 29 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query1020 ordered_query1972 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 29
    15 29 162 2 4 4 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1034 ordered_query1034 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 15 29 15 162 2 13 13 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1958
    ordered_query1958 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0377 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 29 15 15 0 0 29 15 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1972 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1958 (by decide +kernel) )) scalar063_06)

theorem coefficient_0914_0969 :
    rowColumnCheck integerGrams directData pair0914 969 = true :=
  row_decoded_column integerGrams directData pair0914 pair0969 969 pair_query0969.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0914 pair0969 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0914 pair0969 15 29 16 33 0 0 0 0 0 pair_query0914.permutations pair_query0969.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0914 pair0969 914 969 162 2 4 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0914 pair_query0969 holo_map162 holo_dim2 holo_nums2 entry_holo2_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    16 33 29 194 3 2 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1021 ordered_query2240 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 33 16 29 96 2 4 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1038 ordered_query1101 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 16 33 15 96 2 21 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1959 ordered_query2226
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 33 16 15 194 3 15 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1976 ordered_query1087 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_0914_1018 :
    rowColumnCheck integerGrams directData pair0914 1018 = true :=
  row_decoded_column integerGrams directData pair0914 pair1018 1018 pair_query1018.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0914 pair1018 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0914
    pair1018 15 29 17 32 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0914.permutations pair_query1018.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0914 pair1018 914 1018 162 2 4 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0914 pair_query1018 holo_map162
    holo_dim2 holo_nums2 entry_holo2_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 17 32 29 202 3 4 16 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1022 ordered_query2173 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 32 17 29 104 3 4 16 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1037 ordered_query1168 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 17 32 15 104 3 15 9 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1960 ordered_query2159
    mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 32 17 15 202 3 15 9 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1975 ordered_query1154 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0914_1066 :
    rowColumnCheck integerGrams directData pair0914 1066 = true :=
  row_decoded_column integerGrams directData pair0914 pair1066 1066 pair_query1066.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0914 pair1066 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0914 pair1066 15 29 18 31 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0914.permutations
    pair_query1066.permutations (row_hnum_of_cached_queries integerGrams directData pair0914 pair1066 914 1066 162 2 4 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0914
    pair_query1066 holo_map162 holo_dim2 holo_nums2 entry_holo2_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 18 31 29 74 3 4 16 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1023 ordered_query2106 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    31 18 29 232 3 4 16 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1036 ordered_query1235 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 18 31 15 232 3 15 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1961 ordered_query2092 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    31 18 15 74 3 15 9 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1974 ordered_query1221 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0279 (by decide +kernel) )) scalar063_02)

theorem coefficient_0914_1113 :
    rowColumnCheck integerGrams directData pair0914 1113 = true :=
  row_decoded_column integerGrams directData pair0914 pair1113 1113 pair_query1113.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0914 pair1113 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0914 pair1113 15 29 19 30 0 0 0 0 0 pair_query0914.permutations pair_query1113.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0914 pair1113 914 1113 162 2 4 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0914 pair_query1113 holo_map162 holo_dim2 holo_nums2 entry_holo2_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    15 19 30 29 66 2 4 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1024 ordered_query2039 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 30 19 29 224 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1035 ordered_query1302 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 19 30 15 224 3 15 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1962 ordered_query2025 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 30 19 15 66 2 21 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1973 ordered_query1288 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) )) scalar065_10)

theorem coefficient_0914_1905 :
    rowColumnCheck integerGrams directData pair0914 1905 = true :=
  row_decoded_column integerGrams directData pair0914 pair1905 1905 pair_query1905.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0914 pair1905 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0914 pair1905 15 29 40 45 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0914.permutations
    pair_query1905.permutations (row_hnum_of_cached_queries integerGrams directData pair0914 pair1905 914 1905 162 2 4 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0914
    pair_query1905 holo_map162 holo_dim2 holo_nums2 entry_holo2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 40 45 29 65 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1045 ordered_query3044 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    45 40 29 227 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1050 ordered_query2709 mixed_map227 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 40 45 15 227 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1983
    ordered_query3030 mixed_map227 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 45 40 15 65 2 6 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1988 ordered_query2695 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0181
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0914_2130 :
    rowColumnCheck integerGrams directData pair0914 2130 = true :=
  row_decoded_column integerGrams directData pair0914 pair2130 2130 pair_query2130.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0914 pair2130 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0914 pair2130 15 29 50 55 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0914.permutations
    pair_query2130.permutations (row_hnum_of_cached_queries integerGrams directData pair0914 pair2130 914 2130 162 2 4 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0914
    pair_query2130 holo_map162 holo_dim2 holo_nums2 entry_holo2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 50 55 29 81 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1055 ordered_query3714 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    55 50 29 243 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1060 ordered_query3379 mixed_map243 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 50 55 15 243 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1993
    ordered_query3700 mixed_map243 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 55 50 15 81 2 6 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1998 ordered_query3365 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0181
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0914_2255 :
    rowColumnCheck integerGrams directData pair0914 2255 = true :=
  row_decoded_column integerGrams directData pair0914 pair2255 2255 pair_query2255.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0914 pair2255 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0914 pair2255 15 29 60 65 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0914.permutations
    pair_query2255.permutations (row_hnum_of_cached_queries integerGrams directData pair0914 pair2255 914 2255 162 2 4 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0914
    pair_query2255 holo_map162 holo_dim2 holo_nums2 entry_holo2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 60 65 29 80 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1065 ordered_query4384 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 15 65 60 29 242 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1070 ordered_query4049 mixed_map242 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 60 65 15 242 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query2003 ordered_query4370 mixed_map242 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    65 60 15 80 2 6 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2008 ordered_query4035 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0181 (by decide +kernel) )) scalar063_05)

theorem coefficient_0915_0231 :
    rowColumnCheck integerGrams directData pair0915 231 = true :=
  row_decoded_column integerGrams directData pair0915 pair0231 231 pair_query0231.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0915 pair0231 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0915
    pair0231 15 30 3 36 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0915.permutations pair_query0231.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0915 pair0231 915 231 224 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0915 pair_query0231 holo_map224
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3 36 30 64 1 13 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1008 ordered_query2442 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0536 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 36 3 30 160 2 4 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1041 ordered_query0231 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 3 36 15 160 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2013
    ordered_query2427 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 36 3 15 64 1 6 3 40 1
    1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2046 ordered_query0216 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0243
    (by decide +kernel) )) scalar036_02)

theorem coefficient_0915_0476 :
    rowColumnCheck integerGrams directData pair0915 476 = true :=
  row_decoded_column integerGrams directData pair0915 pair0476 476 pair_query0476.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0915 pair0476 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0915 pair0476 15 30 7 35 0 0 0 0 0 pair_query0915.permutations pair_query0476.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0915 pair0476 915 476 224 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0915 pair_query0476 holo_map224 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7
    35 30 68 1 33 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1012 ordered_query2375 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1336 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 35 7 30 164 3 6 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1040 ordered_query0499 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 7 35 15 164 3 7 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2017 ordered_query2360 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 35 7 15 68 1 6 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2045 ordered_query0484 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0915_0705 :
    rowColumnCheck integerGrams directData pair0915 705 = true :=
  row_decoded_column integerGrams directData pair0915 pair0705 705 pair_query0705.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0915 pair0705 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0915 pair0705 15 30 11 34 0 0 0 0 0 pair_query0915.permutations pair_query0705.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0915 pair0705 915 705 224 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0915 pair_query0705 holo_map224 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    11 34 30 4 1 33 16 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1016 ordered_query2308 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1336 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 34 11 30 228 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1039 ordered_query0767 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 11 34 15 228 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2021 ordered_query2293 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 34 11 15 4 1 6 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2044 ordered_query0752 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0915_0759 :
    rowColumnCheck integerGrams directData pair0915 759 = true :=
  row_decoded_column integerGrams directData pair0915 pair0759 759 pair_query0759.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0915 pair0759 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0915
    pair0759 15 30 12 33 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0915.permutations pair_query0759.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0915 pair0759 915 759 224 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0915 pair_query0759 holo_map224
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12 33 30 128 1 13 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1017 ordered_query2241 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0536 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 33 12 30 96 2 4 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1038 ordered_query0834 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 12 33 15 96 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2022
    ordered_query2226 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 33 12 15 128 1 6 3 40
    1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2043 ordered_query0819 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0243
    (by decide +kernel) )) scalar036_02)

theorem coefficient_0915_0812 :
    rowColumnCheck integerGrams directData pair0915 812 = true :=
  row_decoded_column integerGrams directData pair0915 pair0812 812 pair_query0812.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0915 pair0812 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0915 pair0812 15 30 13 32 0 0 0 0 0 pair_query0915.permutations pair_query0812.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0915 pair0812 915 812 224 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0915 pair_query0812 holo_map224 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    13 32 30 136 1 33 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1018 ordered_query2174 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1336 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 32 13 30 104 3 4 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1037 ordered_query0901 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 13 32 15 104 3 7 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2023 ordered_query2159 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 32 13 15 136 1 6 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2042 ordered_query0886
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0915_0864 :
    rowColumnCheck integerGrams directData pair0915 864 = true :=
  row_decoded_column integerGrams directData pair0915 pair0864 864 pair_query0864.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0915 pair0864 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0915 pair0864 15 30 14 31 0 0 0 0 0 pair_query0915.permutations pair_query0864.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0915 pair0864 915 864 224 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0915 pair_query0864 holo_map224 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    14 31 30 8 1 33 16 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1019 ordered_query2107 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1336 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 31 14 30 232 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1036 ordered_query0968 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 14 31 15 232 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2024 ordered_query2092 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 31 14 15 8 1 6 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2041 ordered_query0953 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0915_0915 :
    rowColumnCheck integerGrams directData pair0915 915 = true :=
  row_decoded_column integerGrams directData pair0915 pair0915 915 pair_query0915.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0915 pair0915 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0915 pair0915 15 30 15 30 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0915.permutations
    pair_query0915.permutations (row_hnum_of_cached_queries integerGrams directData pair0915 pair0915 915 915 224 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0915
    pair_query0915 holo_map224 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 30 30 0 0 15 30 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query1020 ordered_query2040 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1035 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 15 30 15 30 224 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query1035 ordered_query1035 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 15 30 15 224 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query2025 ordered_query2025 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    30 15 15 0 0 30 15 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2040 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2025 (by decide +kernel) )) scalar036_03)

theorem coefficient_0915_1112 :
    rowColumnCheck integerGrams directData pair0915 1112 = true :=
  row_decoded_column integerGrams directData pair0915 pair1112 1112 pair_query1112.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0915 pair1112 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0915 pair1112 15 30 19 29 0 0 0 0 0 pair_query0915.permutations pair_query1112.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0915 pair1112 915 1112 224 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0915 pair_query1112 holo_map224 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    19 29 30 66 2 4 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1024 ordered_query1973 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0133 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 29 19 30 162 2 4 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1034 ordered_query1303 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 19 29 15 162 2 24 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2029 ordered_query1958 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 29 19 15 66 2 24 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2039
    ordered_query1288 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) )) scalar065_10)

theorem coefficient_0915_1247 :
    rowColumnCheck integerGrams directData pair0915 1247 = true :=
  row_decoded_column integerGrams directData pair0915 pair1247 1247 pair_query1247.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0915 pair1247 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0915 pair1247 15 30 22 26 0 0 0 0 0 pair_query0915.permutations pair_query1247.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0915 pair1247 915 1247 224 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0915 pair_query1247 holo_map224 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    22 26 30 130 2 4 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1027 ordered_query1772 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0133 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 26 22 30 98 2 4 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1031 ordered_query1504 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 22 26 15 98 2 24 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2032 ordered_query1757 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 26 22 15 130 2 24 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2036 ordered_query1489 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) )) scalar065_10)

theorem coefficient_0916_0167 :
    rowColumnCheck integerGrams directData pair0916 167 = true :=
  row_decoded_column integerGrams directData pair0916 pair0167 167 pair_query0167.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0916 pair0167 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0916 pair0167 15 31 2 36 0 0 0 0 0 pair_query0916.permutations pair_query0167.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0916 pair0167 916 167 232 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0916 pair_query0167 holo_map232 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 2
    36 31 72 2 19 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1007 ordered_query2443 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 36 2 31 160 2 4 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1041 ordered_query0165 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 2 36 15 160 2 19 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2079 ordered_query2427
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 36 2 15 72 2 4 8 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2113 ordered_query0149 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0120 (by decide +kernel) )) scalar065_10)

theorem coefficient_0916_0416 :
    rowColumnCheck integerGrams directData pair0916 416 = true :=
  row_decoded_column integerGrams directData pair0916 pair0416 416 pair_query0416.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0916 pair0416 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0916
    pair0416 15 31 6 35 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0916.permutations pair_query0416.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0916 pair0416 916 416 232 3 4 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0916 pair_query0416
    holo_map232 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 6 35 31 76 2 27 13 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1011 ordered_query2376 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    35 6 31 164 3 6 3 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1040 ordered_query0433 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 6 35 15 164 3 10 12 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2083
    ordered_query2360 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 35 6 15 76 2 4 22 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2112 ordered_query0417 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0134
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0916_0649 :
    rowColumnCheck integerGrams directData pair0916 649 = true :=
  row_decoded_column integerGrams directData pair0916 pair0649 649 pair_query0649.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0916 pair0649 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0916 pair0649 15 31 10 34 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0916.permutations
    pair_query0649.permutations (row_hnum_of_cached_queries integerGrams directData pair0916 pair0649 916 649 232 3 4 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0916
    pair_query0649 holo_map232 holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 10 34 31 12 2 27 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1015 ordered_query2309 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    34 10 31 228 3 6 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1039 ordered_query0701 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 10 34 15 228 3 10 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2087 ordered_query2293 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    34 10 15 12 2 4 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2111 ordered_query0685 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0134 (by decide +kernel) )) scalar056_02)

theorem coefficient_0916_0758 :
    rowColumnCheck integerGrams directData pair0916 758 = true :=
  row_decoded_column integerGrams directData pair0916 pair0758 758 pair_query0758.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0916 pair0758 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0916 pair0758 15 31 12 32 0 0 0 0 0 pair_query0916.permutations pair_query0758.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0916 pair0758 916 758 232 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0916 pair_query0758 holo_map232 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    12 32 31 128 1 13 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1017 ordered_query2175 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0546 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 32 12 31 104 3 4 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1037 ordered_query0835 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 12 32 15 104 3 8 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2089 ordered_query2159 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 32 12 15 128 1 36 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2109 ordered_query0819
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1443 (by decide +kernel) )) scalar065_10)

theorem coefficient_0916_0813 :
    rowColumnCheck integerGrams directData pair0916 813 = true :=
  row_decoded_column integerGrams directData pair0916 pair0813 813 pair_query0813.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0916 pair0813 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0916
    pair0813 15 31 13 33 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0916.permutations pair_query0813.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0916 pair0813 916 813 232 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0916 pair_query0813
    holo_map232 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 13 33 31 136 1 33 36 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1018 ordered_query2242 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1356 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    33 13 31 96 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1038 ordered_query0902 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 13 33 15 96 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2090 ordered_query2226 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 33 13 15 136 1 26 23 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2110 ordered_query0886 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1063 (by decide +kernel) )) scalar036_01)

theorem coefficient_0916_0863 :
    rowColumnCheck integerGrams directData pair0916 863 = true :=
  row_decoded_column integerGrams directData pair0916 pair0863 863 pair_query0863.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0916 pair0863 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0916 pair0863 15 31 14 30 0 0 0 0 0 pair_query0916.permutations pair_query0863.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0916 pair0863 916 863 232 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0916 pair_query0863 holo_map232 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    14 30 31 8 1 33 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1019 ordered_query2041 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1326 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 30 14 31 224 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1035 ordered_query0969 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 14 30 15 224 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2091 ordered_query2025 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 30 14 15 8 1 16 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2107 ordered_query0953 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0916_0916 :
    rowColumnCheck integerGrams directData pair0916 916 = true :=
  row_decoded_column integerGrams directData pair0916 pair0916 916 pair_query0916.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0916 pair0916 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0916
    pair0916 15 31 15 31 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0916.permutations pair_query0916.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0916 pair0916 916 916 232 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0916 pair_query0916 holo_map232
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 31 31 0 0 15 31 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1020 ordered_query2108 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 31
    15 31 232 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1036 ordered_query1036 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 15 31 15 232 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2092
    ordered_query2092 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 15 15 0 0 31 15 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2108 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2092 (by decide +kernel) )) scalar056_13)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
