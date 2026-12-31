/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First006/Proofs/ColumnBatches/Batch004
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First006/Proofs/ColumnBatches/Batch004.coefficient_0405_0345
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0405_0345 :
    rowColumnCheck integerGrams directData pair0405 345 = true :=
  row_decoded_column integerGrams directData pair0405 pair0345 345 pair_query0345.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0405 pair0345 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0405
    pair0345 6 24 5 25 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0405.permutations pair_query0345.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0405 pair0345 405 345 166 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0405 pair_query0345
    holo_map166 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 5 25 24 128 1 21 25 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0407 ordered_query1699 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0865 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    25 5 24 38 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0427 ordered_query0359 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 5 25 6 38 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1613
    ordered_query1681 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 25 5 6 128 1 35 31 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1633 ordered_query0341 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1431
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0405_0405 :
    rowColumnCheck integerGrams directData pair0405 405 = true :=
  row_decoded_column integerGrams directData pair0405 pair0405 405 pair_query0405.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0405 pair0405 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0405
    pair0405 6 24 6 24 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0405.permutations pair_query0405.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0405 pair0405 405 405 166 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0405 pair_query0405 holo_map166
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 24 24 0 0 6 24 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0408 ordered_query1632 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0426 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 24 6
    24 166 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0426 ordered_query0426 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 6 24 6 166 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1614
    ordered_query1614 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 24 6 6 0 0 24 6 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1632 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1614 (by decide +kernel) )) scalar056_13)

theorem coefficient_0405_0464 :
    rowColumnCheck integerGrams directData pair0405 464 = true :=
  row_decoded_column integerGrams directData pair0405 pair0464 464 pair_query0464.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0405 pair0464 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0405 pair0464 6 24 7 23 0 0 0 0 0 pair_query0405.permutations pair_query0464.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0405 pair0464 405 464 166 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0405 pair_query0464 holo_map166 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 7
    23 24 8 1 21 5 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0409 ordered_query1565 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0845 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 23 7 24 174 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0425 ordered_query0493 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0040
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 7 23 6 174 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1615 ordered_query1547 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 23 7 6 8 1 15 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1631 ordered_query0475 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0631 (by decide +kernel) )) scalar065_10)

theorem coefficient_0405_0700 :
    rowColumnCheck integerGrams directData pair0405 700 = true :=
  row_decoded_column integerGrams directData pair0405 pair0700 700 pair_query0700.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0405 pair0700 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0405 pair0700 6 24 11 29 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0405.permutations
    pair_query0700.permutations (row_hnum_of_cached_queries integerGrams directData pair0405 pair0700 405 700 166 3 3 5 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0405
    pair_query0700 holo_map166 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 11 29 24 72 2 26 12 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0413 ordered_query1967 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    29 11 24 238 3 5 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0431 ordered_query0761 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 11 29 6 238 3 9 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1619 ordered_query1949 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24
    29 11 6 72 2 3 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1637 ordered_query0743 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0107 (by decide +kernel) )) scalar056_02)

theorem coefficient_0405_0913 :
    rowColumnCheck integerGrams directData pair0405 913 = true :=
  row_decoded_column integerGrams directData pair0405 pair0913 913 pair_query0913.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0405 pair0913 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0405
    pair0913 6 24 15 28 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0405.permutations pair_query0913.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0405 pair0913 405 913 166 3 3 6 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0405 pair_query0913 holo_map166
    holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 15 28 24 76 2 22 12 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0417 ordered_query1900 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0628 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 28 15 24 234 3 6 4 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0430 ordered_query1029 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0112
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 15 28 6 234 3 9 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1623 ordered_query1882
    mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 28 15 6 76 2 3 27 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1636 ordered_query1011 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0111 (by decide +kernel) )) scalar056_06)

theorem coefficient_0405_1117 :
    rowColumnCheck integerGrams directData pair0405 1117 = true :=
  row_decoded_column integerGrams directData pair0405 pair1117 1117 pair_query1117.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0405 pair1117 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0405 pair1117 6 24 19 34 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0405.permutations
    pair_query1117.permutations (row_hnum_of_cached_queries integerGrams directData pair0405 pair1117 405 1117 166 3 3 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0405
    pair_query1117 holo_map166 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 19 34 24 14 3 3 17 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0421 ordered_query2302 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    34 19 24 168 2 2 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0436 ordered_query1297 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 19 34 6 168 2 22 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1627 ordered_query2284 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 24 34 19 6 14 3 14 10 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1642 ordered_query1279 mixed_map014 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) )) scalar056_01)

theorem coefficient_0405_1163 :
    rowColumnCheck integerGrams directData pair0405 1163 = true :=
  row_decoded_column integerGrams directData pair0405 pair1163 1163 pair_query1163.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0405 pair1163 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0405
    pair1163 6 24 20 33 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0405.permutations pair_query1163.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0405 pair1163 405 1163 166 3 3 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0405 pair_query1163
    holo_map166 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 20 33 24 138 2 2 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0422 ordered_query2235 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    33 20 24 44 3 3 17 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0435 ordered_query1364 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 20 33 6 44 3 14 10 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1628
    ordered_query2217 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 33 20 6 138 2 22 11 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1641 ordered_query1346 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0406_0027 :
    rowColumnCheck integerGrams directData pair0406 27 = true :=
  row_decoded_column integerGrams directData pair0406 pair0027 27 pair_query0027.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0406 pair0027 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0406 pair0027 6 25 0 27 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0406.permutations
    pair_query0027.permutations (row_hnum_of_cached_queries integerGrams directData pair0406 pair0027 406 27 38 2 3 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0406
    pair_query0027 holo_map038 holo_dim2 holo_nums2 entry_holo2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 0 27 25 140 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0402 ordered_query1834 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    27 0 25 170 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0429 ordered_query0025 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 0 27 6 170 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query1675
    ordered_query1815 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 27 0 6 140 2 3 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1702 ordered_query0006 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0084
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0406_0281 :
    rowColumnCheck integerGrams directData pair0406 281 = true :=
  row_decoded_column integerGrams directData pair0406 pair0281 281 pair_query0281.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0406 pair0281 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0406 pair0281 6 25 4 23 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0406.permutations
    pair_query0281.permutations (row_hnum_of_cached_queries integerGrams directData pair0406 pair0281 406 281 38 2 3 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0406
    pair_query0281 holo_map038 holo_dim2 holo_nums2 entry_holo2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 4 23 25 136 1 11 5 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0406 ordered_query1566 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0445 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    23 4 25 174 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0425 ordered_query0293 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 4 23 6 174 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1679
    ordered_query1547 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 23 4 6 136 1 15 1 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1698 ordered_query0274 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0601
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0406_0344 :
    rowColumnCheck integerGrams directData pair0406 344 = true :=
  row_decoded_column integerGrams directData pair0406 pair0344 344 pair_query0344.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0406 pair0344 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0406 pair0344 6 25 5 24 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0406.permutations
    pair_query0344.permutations (row_hnum_of_cached_queries integerGrams directData pair0406 pair0344 406 344 38 2 3 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0406
    pair_query0344 holo_map038 holo_dim2 holo_nums2 entry_holo2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 5 24 25 128 1 21 35 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0407 ordered_query1633 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0875 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 24 5 25 166 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0426 ordered_query0360 mixed_map166
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 5 24 6 166 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1680 ordered_query1614 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 25 24 5 6 128 1 25 31 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1699 ordered_query0341 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1031 (by decide +kernel) )) scalar063_00)

theorem coefficient_0406_0406 :
    rowColumnCheck integerGrams directData pair0406 406 = true :=
  row_decoded_column integerGrams directData pair0406 pair0406 406 pair_query0406.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0406 pair0406 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0406
    pair0406 6 25 6 25 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0406.permutations pair_query0406.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0406 pair0406 406 406 38 2 3 3 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0406 pair_query0406 holo_map038 holo_dim2
    holo_nums2 entry_holo2_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 25 25 0 0 6 25 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0408
    ordered_query1700 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0427 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 25 6 25 38 2 3 3 28 1
    1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0427 ordered_query0427 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0087
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 6 25 6 38 2 12 12 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1681 ordered_query1681 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 25 6 6 0 0 25 6 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1700 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1681 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0406_0467 :
    rowColumnCheck integerGrams directData pair0406 467 = true :=
  row_decoded_column integerGrams directData pair0406 pair0467 467 pair_query0467.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0406 pair0467 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0406 pair0467 6 25 7 26 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0406.permutations
    pair_query0467.permutations (row_hnum_of_cached_queries integerGrams directData pair0406 pair0467 406 467 38 2 3 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0406
    pair_query0467 holo_map038 holo_dim2 holo_nums2 entry_holo2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 7 26 25 8 1 21 35 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0409 ordered_query1767 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0875 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    26 7 25 46 3 3 4 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0428 ordered_query0494 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 7 26 6 46 3 9 10 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1682
    ordered_query1748 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 26 7 6 8 1 25 31 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1701 ordered_query0475 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1031
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0406_0529 :
    rowColumnCheck integerGrams directData pair0406 529 = true :=
  row_decoded_column integerGrams directData pair0406 pair0529 529 pair_query0529.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0406 pair0529 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0406 pair0529 6 25 8 29 0 0 0 0 0 pair_query0406.permutations pair_query0529.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0406 pair0529 406 529 38 2 3 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0406 pair_query0529 holo_map038 holo_dim2 holo_nums2 entry_holo2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 8 29
    25 200 2 25 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0410 ordered_query1968 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 29 8 25 238 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0431 ordered_query0561 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 8 29 6 238 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1683 ordered_query1949 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 29 8 6 200 2 3 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1704 ordered_query0542 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0104 (by decide +kernel) )) scalar065_10)

theorem coefficient_0406_0754 :
    rowColumnCheck integerGrams directData pair0406 754 = true :=
  row_decoded_column integerGrams directData pair0406 pair0754 754 pair_query0754.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0406 pair0754 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0406 pair0754 6 25 12 28 0 0 0 0 0 pair_query0406.permutations pair_query0754.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0406 pair0754 406 754 38 2 3 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0406 pair_query0754 holo_map038 holo_dim2 holo_nums2 entry_holo2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 12 28
    25 204 2 21 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0414 ordered_query1901 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 28 12 25 234 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0430 ordered_query0829 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 12 28 6 234 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1687 ordered_query1882 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 28 12 6 204 2 3 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1703 ordered_query0810 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) )) scalar065_10)

theorem coefficient_0406_0970 :
    rowColumnCheck integerGrams directData pair0406 970 = true :=
  row_decoded_column integerGrams directData pair0406 pair0970 970 pair_query0970.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0406 pair0970 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0406 pair0970 6 25 16 34 0 0 0 0 0 pair_query0406.permutations pair_query0970.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0406 pair0970 406 970 38 2 3 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0406 pair_query0970 holo_map038 holo_dim2 holo_nums2 entry_holo2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    16 34 25 142 3 2 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0418 ordered_query2303 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 34 16 25 168 2 2 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0436 ordered_query1097 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 16 34 6 168 2 21 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1691 ordered_query2284
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 34 16 6 142 3 14 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1709 ordered_query1078 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_0406_1160 :
    rowColumnCheck integerGrams directData pair0406 1160 = true :=
  row_decoded_column integerGrams directData pair0406 pair1160 1160 pair_query1160.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0406 pair1160 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0406 pair1160 6 25 20 30 0 0 0 0 0 pair_query0406.permutations pair_query1160.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0406 pair1160 406 1160 38 2 3 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0406 pair_query1160 holo_map038 holo_dim2 holo_nums2 entry_holo2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    20 30 25 138 2 2 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0422 ordered_query2035 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 30 20 25 172 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0432 ordered_query1365 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 20 30 6 172 3 14 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1695 ordered_query2016 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 30 20 6 138 2 21 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1705 ordered_query1346 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) )) scalar065_10)

theorem coefficient_0406_1212 :
    rowColumnCheck integerGrams directData pair0406 1212 = true :=
  row_decoded_column integerGrams directData pair0406 pair1212 1212 pair_query1212.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0406 pair1212 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0406
    pair1212 6 25 21 36 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0406.permutations pair_query1212.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0406 pair1212 406 1212 38 2 3 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0406 pair_query1212 holo_map038
    holo_dim2 holo_nums2 entry_holo2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 21 36 25 202 3 6 17 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0423 ordered_query2437 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 36 21 25 236 3 5 17 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0438 ordered_query1432 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 21 36 6 236 3 14 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1696 ordered_query2418
    mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 36 21 6 202 3 14 12 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1711 ordered_query1413 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0406_1256 :
    rowColumnCheck integerGrams directData pair0406 1256 = true :=
  row_decoded_column integerGrams directData pair0406 pair1256 1256 pair_query1256.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0406 pair1256 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0406 pair1256 6 25 22 35 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0406.permutations
    pair_query1256.permutations (row_hnum_of_cached_queries integerGrams directData pair0406 pair1256 406 1256 38 2 3 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0406
    pair_query1256 holo_map038 holo_dim2 holo_nums2 entry_holo2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 22 35 25 206 3 5 17 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0424 ordered_query2370 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    35 22 25 232 3 6 17 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0437 ordered_query1499 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 22 35 6 232 3 14 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1697 ordered_query2351 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25
    35 22 6 206 3 14 13 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1710 ordered_query1480 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0265 (by decide +kernel) )) scalar063_02)

theorem coefficient_0406_1931 :
    rowColumnCheck integerGrams directData pair0406 1931 = true :=
  row_decoded_column integerGrams directData pair0406 pair1931 1931 pair_query1931.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0406 pair1931 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0406 pair1931 6 25 41 45 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0406.permutations
    pair_query1931.permutations (row_hnum_of_cached_queries integerGrams directData pair0406 pair1931 406 1931 38 2 3 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0406
    pair_query1931 holo_map038 holo_dim2 holo_nums2 entry_holo2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 41 45 25 137 2 2 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0443 ordered_query3040 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    45 41 25 175 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0447 ordered_query2772 mixed_map175 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 41 45 6 175 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1716
    ordered_query3021 mixed_map175 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 45 41 6 137 2 6 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1720 ordered_query2753 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0179
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0406_2146 :
    rowColumnCheck integerGrams directData pair0406 2146 = true :=
  row_decoded_column integerGrams directData pair0406 pair2146 2146 pair_query2146.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0406 pair2146 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0406 pair2146 6 25 51 55 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0406.permutations
    pair_query2146.permutations (row_hnum_of_cached_queries integerGrams directData pair0406 pair2146 406 2146 38 2 3 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0406
    pair_query2146 holo_map038 holo_dim2 holo_nums2 entry_holo2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 51 55 25 153 2 2 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0453 ordered_query3710 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    55 51 25 191 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0457 ordered_query3442 mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 51 55 6 191 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1726
    ordered_query3691 mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 55 51 6 153 2 6 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1730 ordered_query3423 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0179
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0406_2261 :
    rowColumnCheck integerGrams directData pair0406 2261 = true :=
  row_decoded_column integerGrams directData pair0406 pair2261 2261 pair_query2261.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0406 pair2261 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0406 pair2261 6 25 61 65 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0406.permutations
    pair_query2261.permutations (row_hnum_of_cached_queries integerGrams directData pair0406 pair2261 406 2261 38 2 3 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0406
    pair_query2261 holo_map038 holo_dim2 holo_nums2 entry_holo2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 61 65 25 152 2 2 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0463 ordered_query4380 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0071 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 65 61 25 190 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0467 ordered_query4112 mixed_map190 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 61 65 6 190 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query1736 ordered_query4361 mixed_map190 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25
    65 61 6 152 2 6 11 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1740 ordered_query4093 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0179 (by decide +kernel) )) scalar063_05)

theorem coefficient_0407_0093 :
    rowColumnCheck integerGrams directData pair0407 93 = true :=
  row_decoded_column integerGrams directData pair0407 pair0093 93 pair_query0093.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0407 pair0093 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0407 pair0093 6 26 1 27 0 0 0 0 0 pair_query0407.permutations pair_query0093.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0407 pair0093 407 93 46 3 3 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0407 pair_query0093 holo_map046 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 1 27 26
    132 2 18 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0403 ordered_query1835 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 27 1 26 170 2 2 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0429 ordered_query0093 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0064
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 1 27 6 170 2 19 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1743 ordered_query1815 mixed_map170 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 27 1 6 132 2 3 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1769 ordered_query0073 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0093 (by decide +kernel) )) scalar065_10)

theorem coefficient_0407_0282 :
    rowColumnCheck integerGrams directData pair0407 282 = true :=
  row_decoded_column integerGrams directData pair0407 pair0282 282 pair_query0282.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0407 pair0282 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0407 pair0282 6 26 4 24 0 0 0 0 0 pair_query0407.permutations pair_query0282.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0407 pair0282 407 282 46 3 3 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0407 pair_query0282 holo_map046 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 4 24
    26 136 1 11 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0406 ordered_query1634 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0465 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 24 4 26 166 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0426 ordered_query0294 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 4 24 6 166 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1746 ordered_query1614 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 24 4 6 136 1 35 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1766 ordered_query0274 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1401 (by decide +kernel) )) scalar065_10)

theorem coefficient_0407_0343 :
    rowColumnCheck integerGrams directData pair0407 343 = true :=
  row_decoded_column integerGrams directData pair0407 pair0343 343 pair_query0343.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0407 pair0343 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0407 pair0343 6 26 5 23 0 0 0 0 0 pair_query0407.permutations pair_query0343.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0407 pair0343 407 343 46 3 3 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0407 pair_query0343 holo_map046 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 5 23
    26 128 1 21 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0407 ordered_query1567 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0845 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 23 5 26 174 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0425 ordered_query0361 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 5 23 6 174 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1747 ordered_query1547 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 23 5 6 128 1 15 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1765 ordered_query0341 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0631 (by decide +kernel) )) scalar065_10)

theorem coefficient_0407_0407 :
    rowColumnCheck integerGrams directData pair0407 407 = true :=
  row_decoded_column integerGrams directData pair0407 pair0407 407 pair_query0407.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0407 pair0407 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0407
    pair0407 6 26 6 26 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0407.permutations pair_query0407.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0407 pair0407 407 407 46 3 3 3 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0407 pair_query0407 holo_map046 holo_dim3
    holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 26 26 0 0 6 26 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0408
    ordered_query1768 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0428 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 26 6 26 46 3 3 3 18 1
    1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0428 ordered_query0428 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0057
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 6 26 6 46 3 10 10 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1748 ordered_query1748 mixed_map046
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 26 6 6 0 0 26 6 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1768 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1748 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0407_0466 :
    rowColumnCheck integerGrams directData pair0407 466 = true :=
  row_decoded_column integerGrams directData pair0407 pair0466 466 pair_query0466.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0407 pair0466 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0407
    pair0466 6 26 7 25 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0407.permutations pair_query0466.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0407 pair0466 407 466 46 3 3 4 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0407 pair_query0466 holo_map046
    holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 7 25 26 8 1 21 25 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0409 ordered_query1701 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0865 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 25 7 26 38 2 3 4 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0427 ordered_query0495 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0088
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 7 25 6 38 2 13 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1749 ordered_query1681 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 25 7 6 8 1 35 31 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1767 ordered_query0475 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1431 (by decide +kernel) )) scalar036_01)

theorem coefficient_0407_0587 :
    rowColumnCheck integerGrams directData pair0407 587 = true :=
  row_decoded_column integerGrams directData pair0407 pair0587 587 pair_query0587.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0407 pair0587 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0407
    pair0587 6 26 9 29 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0407.permutations pair_query0587.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0407 pair0587 407 587 46 3 3 5 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0407 pair_query0587 holo_map046
    holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 9 29 26 192 2 26 12 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0411 ordered_query1969 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 29 9 26 238 3 5 3 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0431 ordered_query0629 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0093
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 9 29 6 238 3 10 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1751 ordered_query1949
    mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 29 9 6 192 2 3 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1771 ordered_query0609 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0107 (by decide +kernel) )) scalar056_06)

theorem coefficient_0407_0808 :
    rowColumnCheck integerGrams directData pair0407 808 = true :=
  row_decoded_column integerGrams directData pair0407 pair0808 808 pair_query0808.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0407 pair0808 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0407 pair0808 6 26 13 28 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0407.permutations
    pair_query0808.permutations (row_hnum_of_cached_queries integerGrams directData pair0407 pair0808 407 808 46 3 3 6 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0407
    pair_query0808 holo_map046 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 13 28 26 196 2 22 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0415 ordered_query1902 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0628 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    28 13 26 234 3 6 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0430 ordered_query0897 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 13 28 6 234 3 10 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1755 ordered_query1882 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26
    28 13 6 196 2 3 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1770 ordered_query0877 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0111 (by decide +kernel) )) scalar056_02)

theorem coefficient_0407_1020 :
    rowColumnCheck integerGrams directData pair0407 1020 = true :=
  row_decoded_column integerGrams directData pair0407 pair1020 1020 pair_query1020.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0407 pair1020 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0407
    pair1020 6 26 17 34 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0407.permutations pair_query1020.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0407 pair1020 407 1020 46 3 3 7 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0407 pair_query1020 holo_map046
    holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 17 34 26 134 3 3 17 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0419 ordered_query2304 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 34 17 26 168 2 2 26 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0436 ordered_query1165 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 17 34 6 168 2 23 11 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1759
    ordered_query2284 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0655 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 34 17 6 134 3 14 10
    18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1776 ordered_query1145 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0407_1161 :
    rowColumnCheck integerGrams directData pair0407 1161 = true :=
  row_decoded_column integerGrams directData pair0407 pair1161 1161 pair_query1161.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0407 pair1161 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0407 pair1161 6 26 20 31 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0407.permutations
    pair_query1161.permutations (row_hnum_of_cached_queries integerGrams directData pair0407 pair1161 407 1161 46 3 3 8 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0407
    pair_query1161 holo_map046 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 20 31 26 138 2 2 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0422 ordered_query2103 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    31 20 26 164 3 3 17 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0433 ordered_query1366 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 20 31 6 164 3 14 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1762 ordered_query2083 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26
    31 20 6 138 2 23 11 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1773 ordered_query1346 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0655 (by decide +kernel) )) scalar056_02)

theorem coefficient_0408_0025 :
    rowColumnCheck integerGrams directData pair0408 25 = true :=
  row_decoded_column integerGrams directData pair0408 pair0025 25 pair_query0025.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0408 pair0025 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0408 pair0025 6 27 0 25 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0408.permutations
    pair_query0025.permutations (row_hnum_of_cached_queries integerGrams directData pair0408 pair0025 408 25 170 2 2 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0408
    pair_query0025 holo_map170 holo_dim2 holo_nums2 entry_holo2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 0 25 27 140 2 17 3 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0402 ordered_query1702 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0479 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    25 0 27 38 2 3 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0427 ordered_query0027 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 0 25 6 38 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query1809
    ordered_query1681 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 25 0 6 140 2 12 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1834 ordered_query0006 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0336
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0408_0092 :
    rowColumnCheck integerGrams directData pair0408 92 = true :=
  row_decoded_column integerGrams directData pair0408 pair0092 92 pair_query0092.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0408 pair0092 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0408 pair0092 6 27 1 26 0 0 0 0 0 pair_query0408.permutations pair_query0092.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0408 pair0092 408 92 170 2 2 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0408 pair_query0092 holo_map170 holo_dim2 holo_nums2 entry_holo2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 1
    26 27 132 2 18 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0403 ordered_query1769 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0507 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 26 1 27 46 3 3 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0428 ordered_query0094 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 1 26 6 46 3 11 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1810 ordered_query1748 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 26 1 6 132 2 12 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1835 ordered_query0073 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0345 (by decide +kernel) )) scalar065_10)

theorem coefficient_0408_0154 :
    rowColumnCheck integerGrams directData pair0408 154 = true :=
  row_decoded_column integerGrams directData pair0408 pair0154 154 pair_query0154.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0408 pair0154 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0408 pair0154 6 27 2 23 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0408.permutations
    pair_query0154.permutations (row_hnum_of_cached_queries integerGrams directData pair0408 pair0154 408 154 170 2 2 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0408
    pair_query0154 holo_map170 holo_dim2 holo_nums2 entry_holo2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 2 23 27 4 1 12 5 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0404 ordered_query1568 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0485 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    23 2 27 174 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0425 ordered_query0161 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 2 23 6 174 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1811
    ordered_query1547 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 23 2 6 4 1 15 2 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1832 ordered_query0140 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0602
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0408_0219 :
    rowColumnCheck integerGrams directData pair0408 219 = true :=
  row_decoded_column integerGrams directData pair0408 pair0219 219 pair_query0219.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0408 pair0219 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0408 pair0219 6 27 3 24 0 0 0 0 0 pair_query0408.permutations pair_query0219.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0408 pair0219 408 219 170 2 2 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0408 pair_query0219 holo_map170 holo_dim2 holo_nums2 entry_holo2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 3
    24 27 12 2 18 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0405 ordered_query1635 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0507 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 24 3 27 166 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0426 ordered_query0228 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0054
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 3 24 6 166 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1812 ordered_query1614 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 24 3 6 12 2 12 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1833 ordered_query0207 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0345 (by decide +kernel) )) scalar065_10)

theorem coefficient_0408_0408 :
    rowColumnCheck integerGrams directData pair0408 408 = true :=
  row_decoded_column integerGrams directData pair0408 pair0408 408 pair_query0408.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0408 pair0408 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0408
    pair0408 6 27 6 27 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0408.permutations pair_query0408.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0408 pair0408 408 408 170 2 2 2 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0408 pair_query0408 holo_map170
    holo_dim2 holo_nums2 entry_holo2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 27 27 0 0 6 27 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query0408 ordered_query1836 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0429 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 27 6
    27 170 2 2 2 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0429 ordered_query0429 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 6 27 6 170 2 11 11 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1815
    ordered_query1815 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 27 6 6 0 0 27 6 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1836 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1815 (by decide +kernel) )) scalar063_06)

theorem coefficient_0408_0643 :
    rowColumnCheck integerGrams directData pair0408 643 = true :=
  row_decoded_column integerGrams directData pair0408 pair0643 643 pair_query0643.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0408 pair0643 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0408 pair0643 6 27 10 28 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0408.permutations
    pair_query0643.permutations (row_hnum_of_cached_queries integerGrams directData pair0408 pair0643 408 643 170 2 2 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0408
    pair_query0643 holo_map170 holo_dim2 holo_nums2 entry_holo2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 10 28 27 64 1 32 25 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0412 ordered_query1903 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1305 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 28 10 27 234 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0430 ordered_query0697 mixed_map234
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 10 28 6 234 3 13 12 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1819 ordered_query1882 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 28 10 6 64 1 35 22 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1837 ordered_query0676 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1422 (by decide +kernel) )) scalar063_00)

theorem coefficient_0408_0862 :
    rowColumnCheck integerGrams directData pair0408 862 = true :=
  row_decoded_column integerGrams directData pair0408 pair0862 862 pair_query0862.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0408 pair0862 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0408 pair0862 6 27 14 29 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0408.permutations
    pair_query0862.permutations (row_hnum_of_cached_queries integerGrams directData pair0408 pair0862 408 862 170 2 2 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0408
    pair_query0862 holo_map170 holo_dim2 holo_nums2 entry_holo2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 14 29 27 68 1 22 35 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0416 ordered_query1970 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0915 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 29 14 27 238 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0431 ordered_query0965 mixed_map238
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 14 29 6 238 3 12 13 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1823 ordered_query1949 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 29 14 6 68 1 25 32 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1838 ordered_query0944 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1032 (by decide +kernel) )) scalar063_00)

theorem coefficient_0408_0968 :
    rowColumnCheck integerGrams directData pair0408 968 = true :=
  row_decoded_column integerGrams directData pair0408 pair0968 968 pair_query0968.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0408 pair0968 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0408 pair0968 6 27 16 32 0 0 0 0 0 pair_query0408.permutations pair_query0968.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0408 pair0968 408 968 170 2 2 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0408 pair_query0968 holo_map170 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    16 32 27 142 3 2 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0418 ordered_query2171 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 32 16 27 36 2 3 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0434 ordered_query1099 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 16 32 6 36 2 21 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1825 ordered_query2150
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 32 16 6 142 3 15 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1841 ordered_query1078 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_0408_1019 :
    rowColumnCheck integerGrams directData pair0408 1019 = true :=
  row_decoded_column integerGrams directData pair0408 pair1019 1019 pair_query1019.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0408 pair1019 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0408 pair1019 6 27 17 33 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0408.permutations
    pair_query1019.permutations (row_hnum_of_cached_queries integerGrams directData pair0408 pair1019 408 1019 170 2 2 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0408
    pair_query1019 holo_map170 holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 17 33 27 134 3 3 16 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0419 ordered_query2238 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    33 17 27 44 3 3 16 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0435 ordered_query1166 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 17 33 6 44 3 15 10 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1826
    ordered_query2217 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 33 17 6 134 3 15 10 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1842 ordered_query1145 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280
    (by decide +kernel) )) scalar063_02)

theorem coefficient_0408_1065 :
    rowColumnCheck integerGrams directData pair0408 1065 = true :=
  row_decoded_column integerGrams directData pair0408 pair1065 1065 pair_query1065.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0408 pair1065 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0408 pair1065 6 27 18 30 0 0 0 0 0 pair_query0408.permutations pair_query1065.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0408 pair1065 408 1065 170 2 2 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0408 pair_query1065 holo_map170 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    18 30 27 6 2 3 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0420 ordered_query2037 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 30 18 27 172 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0432 ordered_query1233 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 18 30 6 172 3 15 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1827 ordered_query2016 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 30 18 6 6 2 21 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1839 ordered_query1212 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) )) scalar065_10)

theorem coefficient_0408_1114 :
    rowColumnCheck integerGrams directData pair0408 1114 = true :=
  row_decoded_column integerGrams directData pair0408 pair1114 1114 pair_query1114.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0408 pair1114 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0408
    pair1114 6 27 19 31 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0408.permutations pair_query1114.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0408 pair1114 408 1114 170 2 2 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0408 pair_query1114 holo_map170
    holo_dim2 holo_nums2 entry_holo2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 19 31 27 14 3 3 16 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0421 ordered_query2104 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 31 19 27 164 3 3 16 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0433 ordered_query1300 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 19 31 6 164 3 15 10 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1828 ordered_query2083
    mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 31 19 6 14 3 15 10 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1840 ordered_query1279 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280 (by decide +kernel) )) scalar063_01)

theorem coefficient_0408_1878 :
    rowColumnCheck integerGrams directData pair0408 1878 = true :=
  row_decoded_column integerGrams directData pair0408 pair1878 1878 pair_query1878.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0408 pair1878 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0408 pair1878 6 27 39 45 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0408.permutations
    pair_query1878.permutations (row_hnum_of_cached_queries integerGrams directData pair0408 pair1878 408 1878 170 2 2 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0408
    pair_query1878 holo_map170 holo_dim2 holo_nums2 entry_holo2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 39 45 27 5 2 3 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0441 ordered_query3042 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    45 39 27 175 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0447 ordered_query2640 mixed_map175 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 39 45 6 175 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1848
    ordered_query3021 mixed_map175 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 45 39 6 5 2 6 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1854 ordered_query2619 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0180
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0408_2113 :
    rowColumnCheck integerGrams directData pair0408 2113 = true :=
  row_decoded_column integerGrams directData pair0408 pair2113 2113 pair_query2113.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0408 pair2113 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0408 pair2113 6 27 49 55 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0408.permutations
    pair_query2113.permutations (row_hnum_of_cached_queries integerGrams directData pair0408 pair2113 408 2113 170 2 2 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0408
    pair_query2113 holo_map170 holo_dim2 holo_nums2 entry_holo2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 49 55 27 21 2 3 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0451 ordered_query3712 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    55 49 27 191 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0457 ordered_query3310 mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 49 55 6 191 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1858
    ordered_query3691 mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 55 49 6 21 2 6 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1864 ordered_query3289 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0180
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0408_2248 :
    rowColumnCheck integerGrams directData pair0408 2248 = true :=
  row_decoded_column integerGrams directData pair0408 pair2248 2248 pair_query2248.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0408 pair2248 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0408 pair2248 6 27 59 65 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0408.permutations
    pair_query2248.permutations (row_hnum_of_cached_queries integerGrams directData pair0408 pair2248 408 2248 170 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0408
    pair_query2248 holo_map170 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 59 65 27 20 2 3 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0461 ordered_query4382 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0099 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 65 59 27 190 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0467 ordered_query3980 mixed_map190 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 59 65 6 190 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query1868 ordered_query4361 mixed_map190 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    65 59 6 20 2 6 12 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1874 ordered_query3959 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0180 (by decide +kernel) )) scalar063_05)

theorem coefficient_0409_0160 :
    rowColumnCheck integerGrams directData pair0409 160 = true :=
  row_decoded_column integerGrams directData pair0409 pair0160 160 pair_query0160.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0409 pair0160 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0409 pair0160 6 28 2 29 0 0 0 0 0 pair_query0409.permutations pair_query0160.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0409 pair0160 409 160 234 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0409 pair_query0160 holo_map234 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 2
    29 28 4 1 12 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0404 ordered_query1971 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0515 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 29 2 28 238 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0431 ordered_query0162 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0090
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 2 29 6 238 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1878 ordered_query1949 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 29 2 6 4 1 25 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1905 ordered_query0140 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1002 (by decide +kernel) )) scalar065_10)

theorem coefficient_0409_0409 :
    rowColumnCheck integerGrams directData pair0409 409 = true :=
  row_decoded_column integerGrams directData pair0409 pair0409 409 pair_query0409.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0409 pair0409 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0409
    pair0409 6 28 6 28 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0409.permutations pair_query0409.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0409 pair0409 409 409 234 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0409 pair_query0409 holo_map234
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 28 28 0 0 6 28 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0408 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0430 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 28 6
    28 234 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0430 ordered_query0430 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 6 28 6 234 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1882
    ordered_query1882 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 6 6 0 0 28 6 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1904 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1882 (by decide +kernel) )) scalar056_13)

theorem coefficient_0409_0642 :
    rowColumnCheck integerGrams directData pair0409 642 = true :=
  row_decoded_column integerGrams directData pair0409 pair0642 642 pair_query0642.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0409 pair0642 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0409
    pair0642 6 28 10 27 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0409.permutations pair_query0642.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0409 pair0642 409 642 234 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0409 pair_query0642
    holo_map234 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 10 27 28 64 1 32 35 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0412 ordered_query1837 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    27 10 28 170 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0429 ordered_query0698 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 10 27 6 170 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1886
    ordered_query1815 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 27 10 6 64 1 25 22 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1903 ordered_query0676 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1022
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0409_0751 :
    rowColumnCheck integerGrams directData pair0409 751 = true :=
  row_decoded_column integerGrams directData pair0409 pair0751 751 pair_query0751.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0409 pair0751 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0409 pair0751 6 28 12 25 0 0 0 0 0 pair_query0409.permutations pair_query0751.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0409 pair0751 409 751 234 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0409 pair_query0751 holo_map234 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 12
    25 28 204 2 21 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0414 ordered_query1703 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0591 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 25 12 28 38 2 3 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0427 ordered_query0832 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 12 25 6 38 2 18 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1888 ordered_query1681 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 25 12 6 204 2 12 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1901 ordered_query0810
    mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0360 (by decide +kernel) )) scalar065_10)

theorem coefficient_0409_0806 :
    rowColumnCheck integerGrams directData pair0409 806 = true :=
  row_decoded_column integerGrams directData pair0409 pair0806 806 pair_query0806.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0409 pair0806 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0409 pair0806 6 28 13 26 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0409.permutations
    pair_query0806.permutations (row_hnum_of_cached_queries integerGrams directData pair0409 pair0806 409 806 234 3 6 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0409
    pair_query0806 holo_map234 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 13 26 28 196 2 22 3 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0415 ordered_query1770 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0619 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    26 13 28 46 3 3 6 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0428 ordered_query0899 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 13 26 6 46 3 12 10 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1889
    ordered_query1748 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 26 13 6 196 2 12 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1902 ordered_query0877 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0363
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0409_0856 :
    rowColumnCheck integerGrams directData pair0409 856 = true :=
  row_decoded_column integerGrams directData pair0409 pair0856 856 pair_query0856.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0409 pair0856 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0409 pair0856 6 28 14 23 0 0 0 0 0 pair_query0409.permutations pair_query0856.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0409 pair0856 409 856 234 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0409 pair_query0856 holo_map234 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 14
    23 28 68 1 22 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0416 ordered_query1569 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0885 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 23 14 28 174 3 2 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0425 ordered_query0966 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 14 23 6 174 3 12 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1890 ordered_query1547 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 23 14 6 68 1 15 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1899 ordered_query0944 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0632 (by decide +kernel) )) scalar065_10)

theorem coefficient_0409_0909 :
    rowColumnCheck integerGrams directData pair0409 909 = true :=
  row_decoded_column integerGrams directData pair0409 pair0909 909 pair_query0909.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0409 pair0909 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0409
    pair0909 6 28 15 24 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0409.permutations pair_query0909.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0409 pair0909 409 909 234 3 6 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0409 pair_query0909
    holo_map234 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 15 24 28 76 2 22 3 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0417 ordered_query1636 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0619 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    24 15 28 166 3 3 6 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0426 ordered_query1033 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 15 24 6 166 3 12 10 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1891
    ordered_query1614 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 24 15 6 76 2 12 27 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1900 ordered_query1011 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0363
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0409_1071 :
    rowColumnCheck integerGrams directData pair0409 1071 = true :=
  row_decoded_column integerGrams directData pair0409 pair1071 1071 pair_query1071.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0409 pair1071 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0409 pair1071 6 28 18 36 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0409.permutations
    pair_query1071.permutations (row_hnum_of_cached_queries integerGrams directData pair0409 pair1071 409 1071 234 3 6 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0409
    pair_query1071 holo_map234 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 18 36 28 6 2 3 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0420 ordered_query2440 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    36 18 28 236 3 5 16 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0438 ordered_query1234 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 18 36 6 236 3 15 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1894 ordered_query2418 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    36 18 6 6 2 22 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1912 ordered_query1212 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0628 (by decide +kernel) )) scalar056_02)

theorem coefficient_0409_1253 :
    rowColumnCheck integerGrams directData pair0409 1253 = true :=
  row_decoded_column integerGrams directData pair0409 pair1253 1253 pair_query1253.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0409 pair1253 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0409
    pair1253 6 28 22 32 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0409.permutations pair_query1253.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0409 pair1253 409 1253 234 3 6 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0409 pair_query1253
    holo_map234 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 22 32 28 206 3 5 16 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0424 ordered_query2172 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    32 22 28 36 2 3 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0434 ordered_query1502 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 22 32 6 36 2 22 12 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1898 ordered_query2150 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0628 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 28 32 22 6 206 3 15 13 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1908 ordered_query1480 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) )) scalar056_05)

theorem coefficient_0410_0159 :
    rowColumnCheck integerGrams directData pair0410 159 = true :=
  row_decoded_column integerGrams directData pair0410 pair0159 159 pair_query0159.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0410 pair0159 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0410 pair0159 6 29 2 28 0 0 0 0 0 pair_query0410.permutations pair_query0159.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0410 pair0159 410 159 238 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0410 pair_query0159 holo_map238 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 2
    28 29 4 1 12 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0404 ordered_query1905 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0505 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 28 2 29 234 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0430 ordered_query0163 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0108
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 2 28 6 234 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1945 ordered_query1882 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 28 2 6 4 1 35 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1971 ordered_query0140 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1402 (by decide +kernel) )) scalar065_10)

theorem coefficient_0410_0410 :
    rowColumnCheck integerGrams directData pair0410 410 = true :=
  row_decoded_column integerGrams directData pair0410 pair0410 410 pair_query0410.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0410 pair0410 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0410
    pair0410 6 29 6 29 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0410.permutations pair_query0410.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0410 pair0410 410 410 238 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0410 pair_query0410 holo_map238
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 29 29 0 0 6 29 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0408 ordered_query1972 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0431 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 29 6
    29 238 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0431 ordered_query0431 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 6 29 6 238 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1949
    ordered_query1949 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 29 6 6 0 0 29 6 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1972 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1949 (by decide +kernel) )) scalar056_13)

theorem coefficient_0410_0525 :
    rowColumnCheck integerGrams directData pair0410 525 = true :=
  row_decoded_column integerGrams directData pair0410 pair0525 525 pair_query0525.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0410 pair0525 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0410 pair0525 6 29 8 25 0 0 0 0 0 pair_query0410.permutations pair_query0525.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0410 pair0525 410 525 238 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0410 pair_query0525 holo_map238 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 8
    25 29 200 2 25 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0410 ordered_query1704 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0703 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 25 8 29 38 2 3 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0427 ordered_query0565 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 8 25 6 38 2 19 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1951 ordered_query1681 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 25 8 6 200 2 12 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1968 ordered_query0542 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0356 (by decide +kernel) )) scalar065_10)

theorem coefficient_0410_0584 :
    rowColumnCheck integerGrams directData pair0410 584 = true :=
  row_decoded_column integerGrams directData pair0410 pair0584 584 pair_query0584.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0410 pair0584 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0410
    pair0584 6 29 9 26 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0410.permutations pair_query0584.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0410 pair0584 410 584 238 3 5 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0410 pair_query0584
    holo_map238 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 9 26 29 192 2 26 3 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0411 ordered_query1771 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0731 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 26 9 29 46 3 3 5 18 1 1
    23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0428 ordered_query0632 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0059
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 9 26 6 46 3 13 10 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1952 ordered_query1748 mixed_map046
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 26 9 6 192 2 12 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1969 ordered_query0609 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0359 (by decide +kernel) )) scalar056_06)

theorem coefficient_0410_0638 :
    rowColumnCheck integerGrams directData pair0410 638 = true :=
  row_decoded_column integerGrams directData pair0410 pair0638 638 pair_query0638.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0410 pair0638 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0410 pair0638 6 29 10 23 0 0 0 0 0 pair_query0410.permutations pair_query0638.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0410 pair0638 410 638 238 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0410 pair_query0638 holo_map238 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 10
    23 29 64 1 32 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0412 ordered_query1570 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1285 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 23 10 29 174 3 2 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0425 ordered_query0699 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 10 23 6 174 3 13 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1953 ordered_query1547 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 23 10 6 64 1 15 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1966 ordered_query0676 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0622 (by decide +kernel) )) scalar065_10)

theorem coefficient_0410_0695 :
    rowColumnCheck integerGrams directData pair0410 695 = true :=
  row_decoded_column integerGrams directData pair0410 pair0695 695 pair_query0695.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0410 pair0695 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0410 pair0695 6 29 11 24 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0410.permutations
    pair_query0695.permutations (row_hnum_of_cached_queries integerGrams directData pair0410 pair0695 410 695 238 3 5 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0410
    pair_query0695 holo_map238 holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 11 24 29 72 2 26 3 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0413 ordered_query1637 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0731 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    24 11 29 166 3 3 5 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0426 ordered_query0766 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 11 24 6 166 3 13 10 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1954
    ordered_query1614 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 24 11 6 72 2 12 23 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1967 ordered_query0743 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0359
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0410_0860 :
    rowColumnCheck integerGrams directData pair0410 860 = true :=
  row_decoded_column integerGrams directData pair0410 pair0860 860 pair_query0860.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0410 pair0860 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0410
    pair0860 6 29 14 27 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0410.permutations pair_query0860.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0410 pair0860 410 860 238 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0410 pair_query0860
    holo_map238 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 14 27 29 68 1 22 25 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0416 ordered_query1838 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0905 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    27 14 29 170 2 2 4 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0429 ordered_query0967 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 14 27 6 170 2 13 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1957
    ordered_query1815 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0375 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 27 14 6 68 1 35 32 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1970 ordered_query0944 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1432
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0410_1070 :
    rowColumnCheck integerGrams directData pair0410 1070 = true :=
  row_decoded_column integerGrams directData pair0410 pair1070 1070 pair_query1070.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0410 pair1070 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0410
    pair1070 6 29 18 35 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0410.permutations pair_query1070.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0410 pair1070 410 1070 238 3 5 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0410 pair_query1070
    holo_map238 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 18 35 29 6 2 3 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0420 ordered_query2374 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 35 18 29 232 3 6 16 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0437 ordered_query1235 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 18 35 6 232 3 15 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1961 ordered_query2351
    mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 35 18 6 6 2 23 12 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1978 ordered_query1212 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0656 (by decide +kernel) )) scalar056_06)

theorem coefficient_0410_1208 :
    rowColumnCheck integerGrams directData pair0410 1208 = true :=
  row_decoded_column integerGrams directData pair0410 pair1208 1208 pair_query1208.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0410 pair1208 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0410 pair1208 6 29 21 32 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0410.permutations
    pair_query1208.permutations (row_hnum_of_cached_queries integerGrams directData pair0410 pair1208 410 1208 238 3 5 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0410
    pair_query1208 holo_map238 holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 21 32 29 202 3 6 16 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0423 ordered_query2173 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    32 21 29 36 2 3 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0434 ordered_query1436 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 21 32 6 36 2 23 12 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1964 ordered_query2150 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0656 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 29 32 21 6 202 3 15 12 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1975 ordered_query1413 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) )) scalar056_01)

theorem coefficient_0411_0165 :
    rowColumnCheck integerGrams directData pair0411 165 = true :=
  row_decoded_column integerGrams directData pair0411 pair0165 165 pair_query0165.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0411 pair0165 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0411
    pair0165 6 30 2 34 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0411.permutations pair_query0165.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0411 pair0165 411 165 172 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0411 pair_query0165 holo_map172
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 2 34 30 4 1 12 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0404 ordered_query2308 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0496 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 34 2 30 168 2 2 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0436 ordered_query0164 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 2 34 6 168 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2012
    ordered_query2284 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 34 2 6 4 1 6 2 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2044 ordered_query0140 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0242 (by decide +kernel)
    )) scalar036_02)

theorem coefficient_0411_0290 :
    rowColumnCheck integerGrams directData pair0411 290 = true :=
  row_decoded_column integerGrams directData pair0411 pair0290 290 pair_query0290.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0411 pair0290 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0411
    pair0290 6 30 4 32 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0411.permutations pair_query0290.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0411 pair0290 411 290 172 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0411 pair_query0290 holo_map172
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 4 32 30 136 1 11 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0406 ordered_query2174 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0456 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 32 4 30 36 2 3 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0434 ordered_query0298 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 4 32 6 36 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2014
    ordered_query2150 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 32 4 6 136 1 6 1 40 1
    1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2042 ordered_query0274 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0241
    (by decide +kernel) )) scalar036_02)

theorem coefficient_0411_0353 :
    rowColumnCheck integerGrams directData pair0411 353 = true :=
  row_decoded_column integerGrams directData pair0411 pair0353 353 pair_query0353.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0411 pair0353 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0411 pair0353 6 30 5 33 0 0 0 0 0 pair_query0411.permutations pair_query0353.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0411 pair0353 411 353 172 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0411 pair_query0353 holo_map172 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 5
    33 30 128 1 21 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0407 ordered_query2241 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0856 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 33 5 30 44 3 3 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0435 ordered_query0365 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 5 33 6 44 3 7 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2015 ordered_query2217 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 33 5 6 128 1 6 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2043 ordered_query0341 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0271 (by decide +kernel) )) scalar065_10)

theorem coefficient_0411_0411 :
    rowColumnCheck integerGrams directData pair0411 411 = true :=
  row_decoded_column integerGrams directData pair0411 pair0411 411 pair_query0411.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0411 pair0411 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0411 pair0411 6 30 6 30 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0411.permutations
    pair_query0411.permutations (row_hnum_of_cached_queries integerGrams directData pair0411 pair0411 411 411 172 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0411
    pair_query0411 holo_map172 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 30 30 0 0 6 30 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0408 ordered_query2040 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0432 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 30 6 30 172 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0432 ordered_query0432 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 6 30 6 172 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query2016 ordered_query2016 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    30 6 6 0 0 30 6 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2040 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2016 (by decide +kernel) )) scalar036_03)

theorem coefficient_0411_0472 :
    rowColumnCheck integerGrams directData pair0411 472 = true :=
  row_decoded_column integerGrams directData pair0411 pair0472 472 pair_query0472.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0411 pair0472 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0411 pair0472 6 30 7 31 0 0 0 0 0 pair_query0411.permutations pair_query0472.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0411 pair0472 411 472 172 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0411 pair_query0472 holo_map172 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 7
    31 30 8 1 21 16 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0409 ordered_query2107 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0856 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 31 7 30 164 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0433 ordered_query0499 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0056
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 7 31 6 164 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2017 ordered_query2083 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 31 7 6 8 1 6 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2041 ordered_query0475 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0271 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
