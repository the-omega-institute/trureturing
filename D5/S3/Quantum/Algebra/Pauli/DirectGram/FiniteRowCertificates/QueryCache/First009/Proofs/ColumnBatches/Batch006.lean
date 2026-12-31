/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First009/Proofs/ColumnBatches/Batch006
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First009/Proofs/ColumnBatches/Batch006.coefficient_0599_0109
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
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

theorem coefficient_0599_0109 :
    rowColumnCheck integerGrams directData pair0599 109 = true :=
  row_decoded_column integerGrams directData pair0599 pair0109 109 pair_query0109.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0599 pair0109 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0599 pair0109 9 41 1 43 0 0 0 0 0 pair_query0599.permutations pair_query0109.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0599 pair0109 599 109 73 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0599 pair_query0109 holo_map073 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 1
    43 41 68 1 11 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0604 ordered_query2922 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0477 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 43 1 41 13 3 5 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0646 ordered_query0108 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 1 43 9 13 3 11 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2748 ordered_query2890 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 43 1 9 68 1 27 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2790 ordered_query0076 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1081 (by decide +kernel) )) scalar065_10)

theorem coefficient_0599_0362 :
    rowColumnCheck integerGrams directData pair0599 362 = true :=
  row_decoded_column integerGrams directData pair0599 pair0362 362 pair_query0362.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0599 pair0362 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0599
    pair0362 9 41 5 42 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0599.permutations pair_query0362.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0599 pair0362 599 362 73 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0599 pair_query0362
    holo_map073 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 5 42 41 64 1 21 27 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0608 ordered_query2855 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0867 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    42 5 41 9 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0645 ordered_query0376 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 5 42 9 9 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2752
    ordered_query2823 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 42 5 9 64 1 37 31 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2789 ordered_query0344 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1511
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0599_0599 :
    rowColumnCheck integerGrams directData pair0599 599 = true :=
  row_decoded_column integerGrams directData pair0599 pair0599 599 pair_query0599.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0599 pair0599 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0599
    pair0599 9 41 9 41 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0599.permutations pair_query0599.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0599 pair0599 599 599 73 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0599 pair_query0599 holo_map073
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 41 41 0 0 9 41 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0612 ordered_query2788 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0644 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 41 9
    41 73 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0644 ordered_query0644 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 9 41 9 73 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2756
    ordered_query2756 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 41 9 9 0 0 41 9 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2788 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2756 (by decide +kernel) )) scalar056_13)

theorem coefficient_0599_0764 :
    rowColumnCheck integerGrams directData pair0599 764 = true :=
  row_decoded_column integerGrams directData pair0599 pair0764 764 pair_query0764.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0599 pair0764 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0599 pair0764 9 41 12 38 0 0 0 0 0 pair_query0599.permutations pair_query0764.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0599 pair0764 599 764 73 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0599 pair_query0764 holo_map073 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 12
    38 41 12 2 21 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0615 ordered_query2587 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0593 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 38 12 41 69 2 2 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0641 ordered_query0845 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0065
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 12 38 9 69 2 18 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2759 ordered_query2555 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 38 12 9 12 2 14 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2785 ordered_query0813 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0416 (by decide +kernel) )) scalar065_10)

theorem coefficient_0599_0817 :
    rowColumnCheck integerGrams directData pair0599 817 = true :=
  row_decoded_column integerGrams directData pair0599 pair0817 817 pair_query0817.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0599 pair0817 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0599 pair0817 9 41 13 37 0 0 0 0 0 pair_query0599.permutations pair_query0817.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0599 pair0817 599 817 73 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0599 pair_query0817 holo_map073 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 13
    37 41 4 1 21 7 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0616 ordered_query2520 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0847 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 37 13 41 77 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0640 ordered_query0912 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0042
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 13 37 9 77 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2760 ordered_query2488 mixed_map077 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 37 13 9 4 1 17 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2784 ordered_query0880 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0711 (by decide +kernel) )) scalar065_10)

theorem coefficient_0599_0873 :
    rowColumnCheck integerGrams directData pair0599 873 = true :=
  row_decoded_column integerGrams directData pair0599 pair0873 873 pair_query0873.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0599 pair0873 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0599 pair0873 9 41 14 40 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0599.permutations
    pair_query0873.permutations (row_hnum_of_cached_queries integerGrams directData pair0599 pair0873 599 873 73 3 5 3 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0599
    pair_query0873 holo_map073 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 14 40 41 132 2 23 5 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0617 ordered_query2721 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0649 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    40 14 41 205 3 3 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0643 ordered_query0979 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 14 40 9 205 3 12 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2761 ordered_query2689 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    40 14 9 132 2 14 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2787 ordered_query0947 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0418 (by decide +kernel) )) scalar056_02)

theorem coefficient_0599_0924 :
    rowColumnCheck integerGrams directData pair0599 924 = true :=
  row_decoded_column integerGrams directData pair0599 pair0924 924 pair_query0924.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0599 pair0924 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0599
    pair0924 9 41 15 39 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0599.permutations pair_query0924.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0599 pair0924 599 924 73 3 5 4 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0599 pair_query0924 holo_map073
    holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 15 39 41 140 2 22 5 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0618 ordered_query2654 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0621 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 39 15 41 197 3 4 6 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0642 ordered_query1046 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0078
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 15 39 9 197 3 12 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2762 ordered_query2622
    mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 39 15 9 140 2 14 27 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2786 ordered_query1014 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0419 (by decide +kernel) )) scalar056_06)

theorem coefficient_0599_2103 :
    rowColumnCheck integerGrams directData pair0599 2103 = true :=
  row_decoded_column integerGrams directData pair0599 pair2103 2103 pair_query2103.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0599 pair2103 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0599 pair2103 9 41 48 63 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0599.permutations
    pair_query2103.permutations (row_hnum_of_cached_queries integerGrams directData pair0599 pair2103 599 2103 73 3 5 7 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0599
    pair_query2103 holo_map073 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 48 63 41 85 2 2 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0651 ordered_query4262 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    63 48 41 28 3 5 14 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0666 ordered_query3257 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 48 63 9 28 3 17 13 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2795
    ordered_query4230 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 63 48 9 85 2 22 11 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2810 ordered_query3225 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0599_2178 :
    rowColumnCheck integerGrams directData pair0599 2178 = true :=
  row_decoded_column integerGrams directData pair0599 pair2178 2178 pair_query2178.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0599 pair2178 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0599
    pair2178 9 41 53 58 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0599.permutations pair_query2178.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0599 pair2178 599 2178 73 3 5 8 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0599 pair_query2178 holo_map073
    holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 53 58 41 29 3 5 16 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0656 ordered_query3927 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 58 53 41 84 2 2 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0661 ordered_query3592 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 53 58 9 84 2 26 11 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2800
    ordered_query3895 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0739 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 58 53 9 29 3 15 13 18
    (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2805 ordered_query3560 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0600_0038 :
    rowColumnCheck integerGrams directData pair0600 38 = true :=
  row_decoded_column integerGrams directData pair0600 pair0038 38 pair_query0038.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0600 pair0038 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0600 pair0038 9 42 0 38 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0600.permutations
    pair_query0038.permutations (row_hnum_of_cached_queries integerGrams directData pair0600 pair0038 600 38 9 2 3 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0600
    pair_query0038 holo_map009 holo_dim2 holo_nums2 entry_holo2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 0 38 42 76 2 17 5 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0603 ordered_query2588 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0481 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    38 0 42 69 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0641 ordered_query0042 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 0 38 9 69 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query2814
    ordered_query2555 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 38 0 9 76 2 14 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2852 ordered_query0009 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0392
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0600_0103 :
    rowColumnCheck integerGrams directData pair0600 103 = true :=
  row_decoded_column integerGrams directData pair0600 pair0103 103 pair_query0103.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0600 pair0103 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0600 pair0103 9 42 1 37 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0600.permutations
    pair_query0103.permutations (row_hnum_of_cached_queries integerGrams directData pair0600 pair0103 600 103 9 2 3 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0600
    pair_query0103 holo_map009 holo_dim2 holo_nums2 entry_holo2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 1 37 42 68 1 11 7 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0604 ordered_query2521 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0447 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    37 1 42 77 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0640 ordered_query0109 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 1 37 9 77 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2815
    ordered_query2488 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 37 1 9 68 1 17 1 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2851 ordered_query0076 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0681
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0600_0171 :
    rowColumnCheck integerGrams directData pair0600 171 = true :=
  row_decoded_column integerGrams directData pair0600 pair0171 171 pair_query0171.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0600 pair0171 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0600 pair0171 9 42 2 40 0 0 0 0 0 pair_query0600.permutations pair_query0171.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0600 pair0171 600 171 9 2 3 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0600 pair_query0171 holo_map009 holo_dim2 holo_nums2 entry_holo2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 2 40
    42 196 2 19 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0605 ordered_query2722 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0537 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 40 2 42 205 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0643 ordered_query0176 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 2 40 9 205 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2816 ordered_query2689 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 40 2 9 196 2 14 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2854 ordered_query0143 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0400 (by decide +kernel) )) scalar065_10)

theorem coefficient_0600_0234 :
    rowColumnCheck integerGrams directData pair0600 234 = true :=
  row_decoded_column integerGrams directData pair0600 pair0234 234 pair_query0234.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0600 pair0234 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0600 pair0234 9 42 3 39 0 0 0 0 0 pair_query0600.permutations pair_query0234.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0600 pair0234 600 234 9 2 3 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0600 pair_query0234 holo_map009 holo_dim2 holo_nums2 entry_holo2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 3 39
    42 204 2 18 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0606 ordered_query2655 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0509 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 39 3 42 197 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0642 ordered_query0243 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 3 39 9 197 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2817 ordered_query2622 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 39 3 9 204 2 14 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2853 ordered_query0210 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0401 (by decide +kernel) )) scalar065_10)

theorem coefficient_0600_0361 :
    rowColumnCheck integerGrams directData pair0600 361 = true :=
  row_decoded_column integerGrams directData pair0600 pair0361 361 pair_query0361.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0600 pair0361 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0600 pair0361 9 42 5 41 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0600.permutations
    pair_query0361.permutations (row_hnum_of_cached_queries integerGrams directData pair0600 pair0361 600 361 9 2 3 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0600
    pair_query0361 holo_map009 holo_dim2 holo_nums2 entry_holo2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 5 41 42 64 1 21 37 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0608 ordered_query2789 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0877 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 41 5 42 73 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0644 ordered_query0377 mixed_map073
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 5 41 9 73 3 12 13 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2819 ordered_query2756 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 42 41 5 9 64 1 27 31 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2855 ordered_query0344 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1111 (by decide +kernel) )) scalar063_00)

theorem coefficient_0600_0600 :
    rowColumnCheck integerGrams directData pair0600 600 = true :=
  row_decoded_column integerGrams directData pair0600 pair0600 600 pair_query0600.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0600 pair0600 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0600
    pair0600 9 42 9 42 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0600.permutations pair_query0600.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0600 pair0600 600 600 9 2 3 3 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0600 pair_query0600 holo_map009 holo_dim2
    holo_nums2 entry_holo2_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 42 42 0 0 9 42 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0612
    ordered_query2856 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0645 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 42 9 42 9 2 3 3 28 1 1
    17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0645 ordered_query0645 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0087
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 9 42 9 9 2 12 12 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2823 ordered_query2823 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 42 9 9 0 0 42 9 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2856 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2823 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0600_0823 :
    rowColumnCheck integerGrams directData pair0600 823 = true :=
  row_decoded_column integerGrams directData pair0600 pair0823 823 pair_query0823.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0600 pair0823 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0600 pair0823 9 42 13 43 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0600.permutations
    pair_query0823.permutations (row_hnum_of_cached_queries integerGrams directData pair0600 pair0823 600 823 9 2 3 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0600
    pair_query0823 holo_map009 holo_dim2 holo_nums2 entry_holo2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 13 43 42 4 1 21 37 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0616 ordered_query2923 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0877 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    43 13 42 13 3 5 6 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0646 ordered_query0913 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 13 43 9 13 3 12 13 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2827
    ordered_query2890 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 43 13 9 4 1 27 31 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2857 ordered_query0880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1111
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0600_1030 :
    rowColumnCheck integerGrams directData pair0600 1030 = true :=
  row_decoded_column integerGrams directData pair0600 pair1030 1030 pair_query1030.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0600 pair1030 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0600 pair1030 9 42 17 44 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0600.permutations
    pair_query1030.permutations (row_hnum_of_cached_queries integerGrams directData pair0600 pair1030 600 1030 9 2 3 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0600
    pair_query1030 holo_map009 holo_dim2 holo_nums2 entry_holo2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 17 44 42 70 2 2 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0620 ordered_query2990 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    44 17 42 79 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0647 ordered_query1181 mixed_map079 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 17 44 9 79 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2831
    ordered_query2957 mixed_map079 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 44 17 9 70 2 5 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2858 ordered_query1148 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0151
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0600_1353 :
    rowColumnCheck integerGrams directData pair0600 1353 = true :=
  row_decoded_column integerGrams directData pair0600 pair1353 1353 pair_query1353.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0600 pair1353 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0600 pair1353 9 42 24 45 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0600.permutations
    pair_query1353.permutations (row_hnum_of_cached_queries integerGrams directData pair0600 pair1353 600 1353 9 2 3 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0600
    pair_query1353 holo_map009 holo_dim2 holo_nums2 entry_holo2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 24 45 42 102 2 2 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0627 ordered_query3057 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    45 24 42 111 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0648 ordered_query1650 mixed_map111 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 24 45 9 111 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2838
    ordered_query3024 mixed_map111 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 45 24 9 102 2 5 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2859 ordered_query1617 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0151
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0600_1627 :
    rowColumnCheck integerGrams directData pair0600 1627 = true :=
  row_decoded_column integerGrams directData pair0600 pair1627 1627 pair_query1627.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0600 pair1627 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0600 pair1627 9 42 31 46 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0600.permutations
    pair_query1627.permutations (row_hnum_of_cached_queries integerGrams directData pair0600 pair1627 600 1627 9 2 3 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0600
    pair_query1627 holo_map009 holo_dim2 holo_nums2 entry_holo2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 31 46 42 100 2 2 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0634 ordered_query3124 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0070 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 46 31 42 109 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0649 ordered_query2119 mixed_map109 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 31 46 9 109 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query2845 ordered_query3091 mixed_map109 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42
    46 31 9 100 2 5 11 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2860 ordered_query2086 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0151 (by decide +kernel) )) scalar063_05)

theorem coefficient_0600_2079 :
    rowColumnCheck integerGrams directData pair0600 2079 = true :=
  row_decoded_column integerGrams directData pair0600 pair2079 2079 pair_query2079.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0600 pair2079 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0600 pair2079 9 42 47 58 0 0 0 0 0 pair_query0600.permutations pair_query2079.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0600 pair2079 600 2079 9 2 3 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0600 pair_query2079 holo_map009 holo_dim2 holo_nums2 entry_holo2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 47
    58 42 93 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0650 ordered_query3928 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 58 47 42 84 2 2 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0661 ordered_query3191 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 47 58 9 84 2 25 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2861 ordered_query3895
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 58 47 9 93 3 15 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2872 ordered_query3158 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_0600_2097 :
    rowColumnCheck integerGrams directData pair0600 2097 = true :=
  row_decoded_column integerGrams directData pair0600 pair2097 2097 pair_query2097.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0600 pair2097 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0600 pair2097 9 42 48 57 0 0 0 0 0 pair_query0600.permutations pair_query2097.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0600 pair2097 600 2097 9 2 3 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0600 pair_query2097 holo_map009 holo_dim2 holo_nums2 entry_holo2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 48
    57 42 85 2 2 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0651 ordered_query3861 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 57 48 42 92 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0660 ordered_query3258 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 48 57 9 92 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2862 ordered_query3828 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 57 48 9 85 2 21 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2871 ordered_query3225 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) )) scalar065_10)

theorem coefficient_0600_2118 :
    rowColumnCheck integerGrams directData pair0600 2118 = true :=
  row_decoded_column integerGrams directData pair0600 pair2118 2118 pair_query2118.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0600 pair2118 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0600 pair2118 9 42 49 60 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0600.permutations
    pair_query2118.permutations (row_hnum_of_cached_queries integerGrams directData pair0600 pair2118 600 2118 9 2 3 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0600
    pair_query2118 holo_map009 holo_dim2 holo_nums2 entry_holo2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 49 60 42 213 3 4 16 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0652 ordered_query4062 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 60 49 42 220 3 3 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0663 ordered_query3325 mixed_map220
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 49 60 9 220 3 17 10 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2863 ordered_query4029 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 42 60 49 9 213 3 15 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2874 ordered_query3292 mixed_map213
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) )) scalar063_02)

theorem coefficient_0600_2134 :
    rowColumnCheck integerGrams directData pair0600 2134 = true :=
  row_decoded_column integerGrams directData pair0600 pair2134 2134 pair_query2134.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0600 pair2134 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0600
    pair2134 9 42 50 59 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0600.permutations pair_query2134.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0600 pair2134 600 2134 9 2 3 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0600 pair_query2134 holo_map009 holo_dim2
    holo_nums2 entry_holo2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 50 59 42 221 3 3 16 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0653 ordered_query3995 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 59 50 42 212 3 4 14 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0662 ordered_query3392 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 50 59 9 212 3 17 9 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2864 ordered_query3962
    mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 59 50 9 221 3 15 10 18 (-1) (-1)
    11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2873 ordered_query3359 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0601_0107 :
    rowColumnCheck integerGrams directData pair0601 107 = true :=
  row_decoded_column integerGrams directData pair0601 pair0107 107 pair_query0107.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0601 pair0107 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0601 pair0107 9 43 1 41 0 0 0 0 0 pair_query0601.permutations pair_query0107.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0601 pair0107 601 107 13 3 5 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0601 pair_query0107 holo_map013 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 1 41
    43 68 1 11 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0604 ordered_query2790 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0467 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 41 1 43 73 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0644 ordered_query0110 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 1 41 9 73 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2882 ordered_query2756 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 41 1 9 68 1 37 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2922 ordered_query0076 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1481 (by decide +kernel) )) scalar065_10)

theorem coefficient_0601_0296 :
    rowColumnCheck integerGrams directData pair0601 296 = true :=
  row_decoded_column integerGrams directData pair0601 pair0296 296 pair_query0296.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0601 pair0296 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0601 pair0296 9 43 4 38 0 0 0 0 0 pair_query0601.permutations pair_query0296.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0601 pair0296 601 296 13 3 5 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0601 pair_query0296 holo_map013 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 4 38
    43 72 2 21 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0607 ordered_query2589 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0593 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 38 4 43 69 2 2 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0641 ordered_query0311 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0064 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 43 4 38 9 69 2 19 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2885 ordered_query2555 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 38 4 9 72 2 14 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2919 ordered_query0277 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0416 (by decide +kernel) )) scalar065_10)

theorem coefficient_0601_0357 :
    rowColumnCheck integerGrams directData pair0601 357 = true :=
  row_decoded_column integerGrams directData pair0601 pair0357 357 pair_query0357.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0601 pair0357 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0601 pair0357 9 43 5 37 0 0 0 0 0 pair_query0601.permutations pair_query0357.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0601 pair0357 601 357 13 3 5 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0601 pair_query0357 holo_map013 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 5 37
    43 64 1 21 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0608 ordered_query2522 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0847 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 37 5 43 77 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0640 ordered_query0378 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0041 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 43 5 37 9 77 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2886 ordered_query2488 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 37 5 9 64 1 17 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2918 ordered_query0344 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0711 (by decide +kernel) )) scalar065_10)

theorem coefficient_0601_0421 :
    rowColumnCheck integerGrams directData pair0601 421 = true :=
  row_decoded_column integerGrams directData pair0601 pair0421 421 pair_query0421.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0601 pair0421 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0601
    pair0421 9 43 6 40 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0601.permutations pair_query0421.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0601 pair0421 601 421 13 3 5 3 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0601 pair_query0421 holo_map013
    holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 6 40 43 192 2 23 5 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0609 ordered_query2723 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0649 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 40 6 43 205 3 3 5 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0643 ordered_query0445 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0059
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 6 40 9 205 3 13 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2887 ordered_query2689
    mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 40 6 9 192 2 14 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2921 ordered_query0411 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0418 (by decide +kernel) )) scalar056_06)

theorem coefficient_0601_0480 :
    rowColumnCheck integerGrams directData pair0601 480 = true :=
  row_decoded_column integerGrams directData pair0601 pair0480 480 pair_query0480.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0601 pair0480 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0601 pair0480 9 43 7 39 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0601.permutations
    pair_query0480.permutations (row_hnum_of_cached_queries integerGrams directData pair0601 pair0480 601 480 13 3 5 4 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0601
    pair_query0480 holo_map013 holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 7 39 43 200 2 22 5 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0610 ordered_query2656 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0621 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    39 7 43 197 3 4 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0642 ordered_query0512 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 7 39 9 197 3 13 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2888 ordered_query2622 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    39 7 9 200 2 14 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2920 ordered_query0478 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0419 (by decide +kernel) )) scalar056_02)

theorem coefficient_0601_0601 :
    rowColumnCheck integerGrams directData pair0601 601 = true :=
  row_decoded_column integerGrams directData pair0601 pair0601 601 pair_query0601.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0601 pair0601 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0601
    pair0601 9 43 9 43 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0601.permutations pair_query0601.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0601 pair0601 601 601 13 3 5 5 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0601 pair_query0601 holo_map013 holo_dim3
    holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 43 43 0 0 9 43 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0612
    ordered_query2924 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0646 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 43 9 43 13 3 5 5 18 1
    1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0646 ordered_query0646 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0095
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 9 43 9 13 3 13 13 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2890 ordered_query2890 mixed_map013
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 43 9 9 0 0 43 9 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2924 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2890 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0601_0822 :
    rowColumnCheck integerGrams directData pair0601 822 = true :=
  row_decoded_column integerGrams directData pair0601 pair0822 822 pair_query0822.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0601 pair0822 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0601
    pair0822 9 43 13 42 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0601.permutations pair_query0822.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0601 pair0822 601 822 13 3 5 6 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0601 pair_query0822 holo_map013
    holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 13 42 43 4 1 21 27 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0616 ordered_query2857 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0867 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 42 13 43 9 2 3 4 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0645 ordered_query0914 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0088
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 13 42 9 9 2 13 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2894 ordered_query2823 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 42 13 9 4 1 37 31 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2923 ordered_query0880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1511 (by decide +kernel) )) scalar036_01)

theorem coefficient_0601_2101 :
    rowColumnCheck integerGrams directData pair0601 2101 = true :=
  row_decoded_column integerGrams directData pair0601 pair2101 2101 pair_query2101.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0601 pair2101 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0601
    pair2101 9 43 48 61 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0601.permutations pair_query2101.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0601 pair2101 601 2101 13 3 5 7 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0601 pair_query2101 holo_map013
    holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 48 61 43 85 2 2 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0651 ordered_query4130 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 61 48 43 88 3 5 14 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0664 ordered_query3259 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 48 61 9 88 3 17 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2929 ordered_query4096
    mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 61 48 9 85 2 23 11 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2942 ordered_query3225 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0655 (by decide +kernel) )) scalar056_06)

theorem coefficient_0601_2149 :
    rowColumnCheck integerGrams directData pair0601 2149 = true :=
  row_decoded_column integerGrams directData pair0601 pair2149 2149 pair_query2149.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0601 pair2149 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0601 pair2149 9 43 51 58 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0601.permutations
    pair_query2149.permutations (row_hnum_of_cached_queries integerGrams directData pair0601 pair2149 601 2149 13 3 5 8 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0601
    pair_query2149 holo_map013 holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 51 58 43 89 3 5 16 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0654 ordered_query3929 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 58 51 43 84 2 2 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0661 ordered_query3460
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 51 58 9 84 2 27 11 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2932 ordered_query3895 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0767 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 58 51 9 89 3 15 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2939
    ordered_query3426 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) )) scalar056_01)

theorem coefficient_0602_0602 :
    rowColumnCheck integerGrams directData pair0602 602 = true :=
  row_decoded_column integerGrams directData pair0602 pair0602 602 pair_query0602.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0602 pair0602 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0602
    pair0602 9 44 9 44 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0602.permutations pair_query0602.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0602 pair0602 602 602 79 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0602 pair_query0602 holo_map079 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 44 44 0 0 9 44 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0612
    ordered_query2992 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0647 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 44 9 44 79 4 0 0 6 1 1
    15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0647 ordered_query0647 mixed_map079 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 9 44 9 79 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2957 ordered_query2957 mixed_map079
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 44 9 9 0 0 44 9 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query2992 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2957 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0602_1028 :
    rowColumnCheck integerGrams directData pair0602 1028 = true :=
  row_decoded_column integerGrams directData pair0602 pair1028 1028 pair_query1028.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0602 pair1028 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0602
    pair1028 9 44 17 42 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0602.permutations pair_query1028.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0602 pair1028 602 1028 79 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0602 pair_query1028 holo_map079
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 17 42 44 70 2 2 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0620 ordered_query2858 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 42 17 44 9 2 3 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0645 ordered_query1183 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0089
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 17 42 9 9 2 14 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2965 ordered_query2823 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0404 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 42 17 9 70 2 14 11 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2990 ordered_query1148 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0403 (by decide +kernel) )) scalar036_00)

theorem coefficient_0602_1214 :
    rowColumnCheck integerGrams directData pair0602 1214 = true :=
  row_decoded_column integerGrams directData pair0602 pair1214 1214 pair_query1214.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0602 pair1214 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0602
    pair1214 9 44 21 38 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0602.permutations pair_query1214.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0602 pair1214 602 1214 79 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0602 pair_query1214 holo_map079
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 21 38 44 10 2 3 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0624 ordered_query2590 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 38 21 44 69 2 2 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0641 ordered_query1451 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0061
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 21 38 9 69 2 14 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2969 ordered_query2555 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0403 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 38 21 9 10 2 14 12 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2986 ordered_query1416 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0404 (by decide +kernel) )) scalar036_00)

theorem coefficient_0603_0603 :
    rowColumnCheck integerGrams directData pair0603 603 = true :=
  row_decoded_column integerGrams directData pair0603 pair0603 603 pair_query0603.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0603 pair0603 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0603
    pair0603 9 45 9 45 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0603.permutations pair_query0603.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0603 pair0603 603 603 111 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0603 pair_query0603 holo_map111 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 45 45 0 0 9 45 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0612
    ordered_query3060 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0648 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 45 9 45 111 4 0 0 6 1
    1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0648 ordered_query0648 mixed_map111 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 9 45 9 111 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3024 ordered_query3024 mixed_map111
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 45 9 9 0 0 45 9 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3060 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3024 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0603_1350 :
    rowColumnCheck integerGrams directData pair0603 1350 = true :=
  row_decoded_column integerGrams directData pair0603 pair1350 1350 pair_query1350.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0603 pair1350 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0603
    pair1350 9 45 24 42 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0603.permutations pair_query1350.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0603 pair1350 603 1350 111 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0603 pair_query1350 holo_map111
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 24 42 45 102 2 2 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0627 ordered_query2859 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 42 24 45 9 2 3 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0645 ordered_query1653 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0090
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 24 42 9 9 2 15 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3039 ordered_query2823 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0432 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 42 24 9 102 2 14 11 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3057 ordered_query1617 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0403 (by decide +kernel) )) scalar036_00)

theorem coefficient_0603_1508 :
    rowColumnCheck integerGrams directData pair0603 1508 = true :=
  row_decoded_column integerGrams directData pair0603 pair1508 1508 pair_query1508.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0603 pair1508 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0603
    pair1508 9 45 28 38 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0603.permutations pair_query1508.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0603 pair1508 603 1508 111 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0603 pair_query1508 holo_map111
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 28 38 45 42 2 3 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0631 ordered_query2591 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 38 28 45 69 2 2 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0641 ordered_query1921 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0062
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 28 38 9 69 2 15 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3043 ordered_query2555 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0431 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 38 28 9 42 2 14 12 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3053 ordered_query1885 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0404 (by decide +kernel) )) scalar036_00)

theorem coefficient_0604_0604 :
    rowColumnCheck integerGrams directData pair0604 604 = true :=
  row_decoded_column integerGrams directData pair0604 pair0604 604 pair_query0604.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0604 pair0604 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0604
    pair0604 9 46 9 46 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0604.permutations pair_query0604.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0604 pair0604 604 604 109 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0604 pair_query0604 holo_map109 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 46 46 0 0 9 46 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0612
    ordered_query3128 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0649 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 46 9 46 109 4 0 0 6 1
    1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0649 ordered_query0649 mixed_map109 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 9 46 9 109 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3091 ordered_query3091 mixed_map109
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 46 9 9 0 0 46 9 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3128 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3091 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0604_1623 :
    rowColumnCheck integerGrams directData pair0604 1623 = true :=
  row_decoded_column integerGrams directData pair0604 pair1623 1623 pair_query1623.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0604 pair1623 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0604
    pair1623 9 46 31 42 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0604.permutations pair_query1623.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0604 pair1623 604 1623 109 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0604 pair_query1623 holo_map109
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 31 42 46 100 2 2 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0634 ordered_query2860 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 42
    31 46 9 2 3 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0645 ordered_query2123 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 31 42 9 9 2 16 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3113
    ordered_query2823 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0460 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 42 31 9 100 2 14 11 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3124 ordered_query2086 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0403 (by decide +kernel) )) scalar036_00)

theorem coefficient_0604_1753 :
    rowColumnCheck integerGrams directData pair0604 1753 = true :=
  row_decoded_column integerGrams directData pair0604 pair1753 1753 pair_query1753.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0604 pair1753 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0604
    pair1753 9 46 35 38 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0604.permutations pair_query1753.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0604 pair1753 604 1753 109 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0604 pair_query1753 holo_map109
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 35 38 46 40 2 3 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0638 ordered_query2592 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 38
    35 46 69 2 2 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0641 ordered_query2391 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 35 38 9 69 2 16 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3117
    ordered_query2555 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0459 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 38 35 9 40 2 14 12 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3120 ordered_query2354 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0404 (by decide +kernel) )) scalar036_00)

theorem coefficient_0605_0118 :
    rowColumnCheck integerGrams directData pair0605 118 = true :=
  row_decoded_column integerGrams directData pair0605 pair0118 118 pair_query0118.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0605 pair0118 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0605
    pair0118 9 47 1 52 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0605.permutations pair_query0118.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0605 pair0118 605 118 93 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0605 pair_query0118 holo_map093
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 1 52 47 68 1 11 18 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0604 ordered_query3531 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0458 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 52 1 47 25 2 3 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0655 ordered_query0114 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0085 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 47 1 52 9 25 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3150 ordered_query3493 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 52 1 9 68 1 8 1 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3201 ordered_query0076 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0321 (by decide +kernel) )) scalar036_02)

theorem coefficient_0605_0373 :
    rowColumnCheck integerGrams directData pair0605 373 = true :=
  row_decoded_column integerGrams directData pair0605 pair0373 373 pair_query0373.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0605 pair0373 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0605 pair0373 9 47 5 53 0 0 0 0 0 pair_query0605.permutations pair_query0373.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0605 pair0373 605 373 93 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0605 pair_query0373 holo_map093 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 5
    53 47 64 1 21 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0608 ordered_query3598 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0858 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 53 5 47 29 3 5 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0656 ordered_query0382 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 5 53 9 29 3 7 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3154 ordered_query3560 mixed_map029 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 53 5 9 64 1 8 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3202 ordered_query0344 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0351 (by decide +kernel) )) scalar065_10)

theorem coefficient_0605_0548 :
    rowColumnCheck integerGrams directData pair0605 548 = true :=
  row_decoded_column integerGrams directData pair0605 pair0548 548 pair_query0548.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0605 pair0548 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0605
    pair0548 9 47 8 48 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0605.permutations pair_query0548.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0605 pair0548 605 548 93 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0605 pair_query0548 holo_map093
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 8 48 47 8 1 12 18 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0611 ordered_query3263 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 48 8 47 85 2 2 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0651 ordered_query0583 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0057 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 47 8 48 9 85 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3157 ordered_query3225 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 48 8 9 8 1 8 2 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3197 ordered_query0545 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0322 (by decide +kernel) )) scalar036_02)

theorem coefficient_0605_0605 :
    rowColumnCheck integerGrams directData pair0605 605 = true :=
  row_decoded_column integerGrams directData pair0605 pair0605 605 pair_query0605.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0605 pair0605 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0605 pair0605 9 47 9 47 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0605.permutations
    pair_query0605.permutations (row_hnum_of_cached_queries integerGrams directData pair0605 pair0605 605 605 93 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0605
    pair_query0605 holo_map093 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 47 47 0 0 9 47 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0612 ordered_query3196 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0650 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 47 9 47 93 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0650 ordered_query0650 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 9 47 9 93 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query3158 ordered_query3158 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    47 9 9 0 0 47 9 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3196 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3158 (by decide +kernel) )) scalar036_03)

theorem coefficient_0605_0665 :
    rowColumnCheck integerGrams directData pair0605 665 = true :=
  row_decoded_column integerGrams directData pair0605 pair0665 665 pair_query0665.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0605 pair0665 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0605 pair0665 9 47 10 50 0 0 0 0 0 pair_query0605.permutations pair_query0665.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0605 pair0665 605 665 93 3 2 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0605 pair_query0665 holo_map093 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 10 50
    47 128 1 32 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0613 ordered_query3397 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1298 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 50 10 47 221 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0653 ordered_query0717 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 10 50 9 221 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3159 ordered_query3359 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 50 10 9 128 1 8 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3199 ordered_query0679 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0342 (by decide +kernel) )) scalar065_10)

theorem coefficient_0605_0720 :
    rowColumnCheck integerGrams directData pair0605 720 = true :=
  row_decoded_column integerGrams directData pair0605 pair0720 720 pair_query0720.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0605 pair0720 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0605 pair0720 9 47 11 49 0 0 0 0 0 pair_query0605.permutations pair_query0720.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0605 pair0720 605 720 93 3 2 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0605 pair_query0720 holo_map093 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 11 49
    47 136 1 22 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0614 ordered_query3330 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0898 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 49 11 47 213 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0652 ordered_query0784 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 11 49 9 213 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3160 ordered_query3292 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 49 11 9 136 1 8 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3198 ordered_query0746 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0352 (by decide +kernel) )) scalar065_10)

theorem coefficient_0605_0831 :
    rowColumnCheck integerGrams directData pair0605 831 = true :=
  row_decoded_column integerGrams directData pair0605 pair0831 831 pair_query0831.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0605 pair0831 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0605 pair0831 9 47 13 51 0 0 0 0 0 pair_query0605.permutations pair_query0831.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0605 pair0831 605 831 93 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0605 pair_query0831 holo_map093 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 13
    51 47 4 1 21 18 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0616 ordered_query3464 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0858 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 51 13 47 89 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0654 ordered_query0918 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0092
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 13 51 9 89 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3162 ordered_query3426 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 51 13 9 4 1 8 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3200 ordered_query0880 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0351 (by decide +kernel) )) scalar065_10)

theorem coefficient_0605_1867 :
    rowColumnCheck integerGrams directData pair0605 1867 = true :=
  row_decoded_column integerGrams directData pair0605 pair1867 1867 pair_query1867.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0605 pair1867 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0605 pair1867 9 47 38 62 0 0 0 0 0 pair_query0605.permutations pair_query1867.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0605 pair1867 605 1867 93 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0605 pair_query1867 holo_map093 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 38
    62 47 69 2 2 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0641 ordered_query4201 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0081 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 62 38 47 24 2 3 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0665 ordered_query2593 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 38 62 9 24 2 20 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3187 ordered_query4163 First066Data.first066_mixed_map024
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 62 38 9 69 2 20 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3211
    ordered_query2555 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) )) scalar065_10)

theorem coefficient_0605_1969 :
    rowColumnCheck integerGrams directData pair0605 1969 = true :=
  row_decoded_column integerGrams directData pair0605 pair1969 1969 pair_query1969.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0605 pair1969 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0605 pair1969 9 47 42 58 0 0 0 0 0 pair_query0605.permutations pair_query1969.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0605 pair1969 605 1969 93 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0605 pair_query1969 holo_map093 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 42
    58 47 9 2 3 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0645 ordered_query3933 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 58 42 47 84 2 2 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0661 ordered_query2861 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 42 58 9 84 2 20 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3191 ordered_query3895 First066Data.first066_mixed_map084
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 58 42 9 9 2 20 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3207
    ordered_query2823 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) )) scalar065_10)

theorem coefficient_0606_0052 :
    rowColumnCheck integerGrams directData pair0606 52 = true :=
  row_decoded_column integerGrams directData pair0606 pair0052 52 pair_query0052.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0606 pair0052 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0606 pair0052 9 48 0 52 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0606.permutations
    pair_query0052.permutations (row_hnum_of_cached_queries integerGrams directData pair0606 pair0052 606 52 85 2 2 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0606
    pair_query0052 holo_map085 holo_dim2 holo_nums2 entry_holo2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 0 52 48 76 2 17 15 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0603 ordered_query3532 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0491 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    52 0 48 25 2 3 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0655 ordered_query0048 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 0 52 9 25 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query3216
    ordered_query3493 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 52 0 9 76 2 6 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3268 ordered_query0009 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0168
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0606_0311 :
    rowColumnCheck integerGrams directData pair0606 311 = true :=
  row_decoded_column integerGrams directData pair0606 pair0311 311 pair_query0311.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0606 pair0311 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0606 pair0311 9 48 4 53 0 0 0 0 0 pair_query0606.permutations pair_query0311.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0606 pair0311 606 311 85 2 2 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0606 pair_query0311 holo_map085 holo_dim2 holo_nums2 entry_holo2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 4
    53 48 72 2 21 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0607 ordered_query3599 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0603 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 53 4 48 29 3 5 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0656 ordered_query0316 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 4 53 9 29 3 8 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3220 ordered_query3560 mixed_map029 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 53 4 9 72 2 6 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3269 ordered_query0277 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0192 (by decide +kernel) )) scalar065_10)

theorem coefficient_0606_0547 :
    rowColumnCheck integerGrams directData pair0606 547 = true :=
  row_decoded_column integerGrams directData pair0606 pair0547 547 pair_query0547.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0606 pair0547 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0606 pair0547 9 48 8 47 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0606.permutations
    pair_query0547.permutations (row_hnum_of_cached_queries integerGrams directData pair0606 pair0547 606 547 85 2 2 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0606
    pair_query0547 holo_map085 holo_dim2 holo_nums2 entry_holo2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 8 47 48 8 1 12 8 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0611 ordered_query3197 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    47 8 48 93 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0650 ordered_query0584 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 8 47 9 93 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3224
    ordered_query3158 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 47 8 9 8 1 18 2 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3263 ordered_query0545 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0722
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0606_0606 :
    rowColumnCheck integerGrams directData pair0606 606 = true :=
  row_decoded_column integerGrams directData pair0606 pair0606 606 pair_query0606.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0606 pair0606 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0606
    pair0606 9 48 9 48 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0606.permutations pair_query0606.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0606 pair0606 606 606 85 2 2 2 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0606 pair_query0606 holo_map085 holo_dim2
    holo_nums2 entry_holo2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 48 48 0 0 9 48 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0612
    ordered_query3264 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0651 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 48 9 48 85 2 2 2 28 1
    1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0651 ordered_query0651 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0058
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 9 48 9 85 2 11 11 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3225 ordered_query3225 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 48 9 9 0 0 48 9 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3264 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3225 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0606_0664 :
    rowColumnCheck integerGrams directData pair0606 664 = true :=
  row_decoded_column integerGrams directData pair0606 pair0664 664 pair_query0664.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0606 pair0664 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0606 pair0664 9 48 10 49 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0606.permutations
    pair_query0664.permutations (row_hnum_of_cached_queries integerGrams directData pair0606 pair0664 606 664 85 2 2 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0606
    pair_query0664 holo_map085 holo_dim2 holo_nums2 entry_holo2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 10 49 48 128 1 32 28 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0613 ordered_query3331 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1308 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 49 10 48 213 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0652 ordered_query0718 mixed_map213
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 10 49 9 213 3 10 9 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3226 ordered_query3292 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 49 10 9 128 1 38 22 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3265 ordered_query0679 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1542 (by decide +kernel) )) scalar063_00)

theorem coefficient_0606_0721 :
    rowColumnCheck integerGrams directData pair0606 721 = true :=
  row_decoded_column integerGrams directData pair0606 pair0721 721 pair_query0721.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0606 pair0721 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0606 pair0721 9 48 11 50 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0606.permutations
    pair_query0721.permutations (row_hnum_of_cached_queries integerGrams directData pair0606 pair0721 606 721 85 2 2 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0606
    pair_query0721 holo_map085 holo_dim2 holo_nums2 entry_holo2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 11 50 48 136 1 22 38 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0614 ordered_query3398 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0918 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 50 11 48 221 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0653 ordered_query0785 mixed_map221
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 11 50 9 221 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3227 ordered_query3359 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 50 11 9 136 1 28 32 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3266 ordered_query0746 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1152 (by decide +kernel) )) scalar063_00)

theorem coefficient_0606_0777 :
    rowColumnCheck integerGrams directData pair0606 777 = true :=
  row_decoded_column integerGrams directData pair0606 pair0777 777 pair_query0777.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0606 pair0777 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0606 pair0777 9 48 12 51 0 0 0 0 0 pair_query0606.permutations pair_query0777.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0606 pair0777 606 777 85 2 2 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0606 pair_query0777 holo_map085 holo_dim2 holo_nums2 entry_holo2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 12
    51 48 12 2 21 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0615 ordered_query3465 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0603 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 51 12 48 89 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0654 ordered_query0852 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 12 51 9 89 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3228 ordered_query3426 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 51 12 9 12 2 6 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3267 ordered_query0813 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0192 (by decide +kernel) )) scalar065_10)

theorem coefficient_0606_1230 :
    rowColumnCheck integerGrams directData pair0606 1230 = true :=
  row_decoded_column integerGrams directData pair0606 pair1230 1230 pair_query1230.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0606 pair1230 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0606 pair1230 9 48 21 54 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0606.permutations
    pair_query1230.permutations (row_hnum_of_cached_queries integerGrams directData pair0606 pair1230 606 1230 85 2 2 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0606
    pair_query1230 holo_map085 holo_dim2 holo_nums2 entry_holo2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 21 54 48 10 2 3 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0624 ordered_query3666 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    54 21 48 95 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0657 ordered_query1455 mixed_map095 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 21 54 9 95 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3237
    ordered_query3627 mixed_map095 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 54 21 9 10 2 6 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3270 ordered_query1416 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0180
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0606_1525 :
    rowColumnCheck integerGrams directData pair0606 1525 = true :=
  row_decoded_column integerGrams directData pair0606 pair1525 1525 pair_query1525.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0606 pair1525 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0606 pair1525 9 48 28 55 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0606.permutations
    pair_query1525.permutations (row_hnum_of_cached_queries integerGrams directData pair0606 pair1525 606 1525 85 2 2 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0606
    pair_query1525 holo_map085 holo_dim2 holo_nums2 entry_holo2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 28 55 48 42 2 3 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0631 ordered_query3733 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    55 28 48 127 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0658 ordered_query1924 mixed_map127 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 28 55 9 127 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3244
    ordered_query3694 mixed_map127 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 55 28 9 42 2 6 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3271 ordered_query1885 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0180
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0606_1771 :
    rowColumnCheck integerGrams directData pair0606 1771 = true :=
  row_decoded_column integerGrams directData pair0606 pair1771 1771 pair_query1771.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0606 pair1771 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0606 pair1771 9 48 35 56 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0606.permutations
    pair_query1771.permutations (row_hnum_of_cached_queries integerGrams directData pair0606 pair1771 606 1771 85 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0606
    pair_query1771 holo_map085 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 35 56 48 40 2 3 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0638 ordered_query3800 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0099 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 56 35 48 125 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0659 ordered_query2393 mixed_map125 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 35 56 9 125 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3251 ordered_query3761 mixed_map125 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48
    56 35 9 40 2 6 12 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3272 ordered_query2354 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0180 (by decide +kernel) )) scalar063_05)

theorem coefficient_0606_1838 :
    rowColumnCheck integerGrams directData pair0606 1838 = true :=
  row_decoded_column integerGrams directData pair0606 pair1838 1838 pair_query1838.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0606 pair1838 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0606 pair1838 9 48 37 62 0 0 0 0 0 pair_query0606.permutations pair_query1838.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0606 pair1838 606 1838 85 2 2 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0606 pair_query1838 holo_map085 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    37 62 48 77 3 2 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0640 ordered_query4202 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 62 37 48 24 2 3 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0665 ordered_query2527 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 37 62 9 24 2 21 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3253 ordered_query4163
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 62 37 9 77 3 14 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3278 ordered_query2488 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_0606_1949 :
    rowColumnCheck integerGrams directData pair0606 1949 = true :=
  row_decoded_column integerGrams directData pair0606 pair1949 1949 pair_query1949.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0606 pair1949 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0606 pair1949 9 48 41 63 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0606.permutations
    pair_query1949.permutations (row_hnum_of_cached_queries integerGrams directData pair0606 pair1949 606 1949 85 2 2 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0606
    pair_query1949 holo_map085 holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 41 63 48 73 3 5 17 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0644 ordered_query4269 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    63 41 48 28 3 5 17 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0666 ordered_query2795 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 41 63 9 28 3 14 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3257
    ordered_query4230 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 63 41 9 73 3 14 13 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3279 ordered_query2756 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265
    (by decide +kernel) )) scalar063_02)

theorem coefficient_0606_1968 :
    rowColumnCheck integerGrams directData pair0606 1968 = true :=
  row_decoded_column integerGrams directData pair0606 pair1968 1968 pair_query1968.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0606 pair1968 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0606 pair1968 9 48 42 57 0 0 0 0 0 pair_query0606.permutations pair_query1968.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0606 pair1968 606 1968 85 2 2 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0606 pair_query1968 holo_map085 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    42 57 48 9 2 3 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0645 ordered_query3867 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 57 42 48 92 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0660 ordered_query2862 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 42 57 9 92 3 14 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3258 ordered_query3828 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 57 42 9 9 2 21 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3273 ordered_query2823 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) )) scalar065_10)

theorem coefficient_0606_1996 :
    rowColumnCheck integerGrams directData pair0606 1996 = true :=
  row_decoded_column integerGrams directData pair0606 pair1996 1996 pair_query1996.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0606 pair1996 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0606
    pair1996 9 48 43 61 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0606.permutations pair_query1996.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0606 pair1996 606 1996 85 2 2 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0606 pair_query1996 holo_map085 holo_dim2
    holo_nums2 entry_holo2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 43 61 48 13 3 5 17 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0646
    ordered_query4135 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 61 43 48 88 3 5 17 18 (-1) (-1)
    11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0664 ordered_query2929 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 43 61 9 88 3 14 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3259 ordered_query4096
    mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 61 43 9 13 3 14 13 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3277 ordered_query2890 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265 (by decide +kernel) )) scalar063_01)

theorem coefficient_0607_0247 :
    rowColumnCheck integerGrams directData pair0607 247 = true :=
  row_decoded_column integerGrams directData pair0607 pair0247 247 pair_query0247.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0607 pair0247 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0607 pair0247 9 49 3 52 0 0 0 0 0 pair_query0607.permutations pair_query0247.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0607 pair0247 607 247 213 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0607 pair_query0247 holo_map213 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 3
    52 49 204 2 18 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0606 ordered_query3533 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0519 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 52 3 49 25 2 3 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0655 ordered_query0250 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 3 52 9 25 2 18 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3286 ordered_query3493 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 52 3 9 204 2 6 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3335 ordered_query0210 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0177 (by decide +kernel) )) scalar065_10)

theorem coefficient_0607_0494 :
    rowColumnCheck integerGrams directData pair0607 494 = true :=
  row_decoded_column integerGrams directData pair0607 pair0494 494 pair_query0494.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0607 pair0494 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0607 pair0494 9 49 7 53 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0607.permutations
    pair_query0494.permutations (row_hnum_of_cached_queries integerGrams directData pair0607 pair0494 607 494 213 3 4 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0607
    pair_query0494 holo_map213 holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 7 53 49 200 2 22 15 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0610 ordered_query3600 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0631 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    53 7 49 29 3 5 4 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0656 ordered_query0518 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 7 53 9 29 3 9 13 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3290
    ordered_query3560 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 53 7 9 200 2 6 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3336 ordered_query0478 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0195
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0607_0550 :
    rowColumnCheck integerGrams directData pair0607 550 = true :=
  row_decoded_column integerGrams directData pair0607 pair0550 550 pair_query0550.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0607 pair0550 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0607 pair0550 9 49 8 50 0 0 0 0 0 pair_query0607.permutations pair_query0550.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0607 pair0550 607 550 213 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0607 pair_query0550 holo_map213 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 8
    50 49 8 1 12 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0611 ordered_query3399 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0518 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 50 8 49 221 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0653 ordered_query0585 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0055
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 8 50 9 221 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3291 ordered_query3359 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 50 8 9 8 1 28 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3333 ordered_query0545 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1122 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
