/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First041/ColumnBatches/Batch004
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First041/ColumnBatches/Batch004.coefficient_1946_1921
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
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

theorem coefficient_1946_1921 :
    rowColumnCheck integerGrams directData pair1946 1921 = true :=
  row_decoded_column integerGrams directData pair1946 pair1921 1921 pair_query1921.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1946 pair1921 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1946
    pair1921 41 60 40 61 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1946.permutations pair_query1921.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1946 pair1921 1946 1921 149 3 8 7 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1946 pair_query1921
    holo_map149 holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 40 61 60 132 2 14 16 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2787 ordered_query4147 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0408 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    61 40 60 17 1 24 23 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2808 ordered_query2740 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0983 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 40 61 41 17 1 33 34 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query4060 ordered_query4128 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1354 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 60 61 40 41 132 2 7 5 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4081 ordered_query2721 mixed_map132 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0201 (by decide +kernel) )) scalar056_07)

theorem coefficient_1946_1946 :
    rowColumnCheck integerGrams directData pair1946 1946 = true :=
  row_decoded_column integerGrams directData pair1946 pair1946 1946 pair_query1946.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1946 pair1946 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1946
    pair1946 41 60 41 60 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1946.permutations pair_query1946.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1946 pair1946 1946 1946 149 3 8 8 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1946 pair_query1946 holo_map149
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 41 60 60 0 0 41 60 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2788 ordered_query4080 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2807 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 60
    41 60 149 3 15 15 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2807 ordered_query2807 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 41 60 41 149 3 16 16 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query4061
    ordered_query4061 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 60 41 41 0 0 60 41 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4080 ordered_query2788 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4061 (by decide +kernel) )) scalar056_13)

theorem coefficient_1947_0047 :
    rowColumnCheck integerGrams directData pair1947 47 = true :=
  row_decoded_column integerGrams directData pair1947 pair0047 47 pair_query0047.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1947 pair0047 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1947 pair0047 41 61 0 47 0 0 0 0 0 pair_query1947.permutations pair_query0047.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1947 pair0047 1947 47 17 1 14 0 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1947 pair_query0047 holo_map017 holo_dim1 holo_nums1 entry_holo1_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    0 47 61 5 2 17 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2747 ordered_query3210 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0496 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 47 0 61 20 2 25 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2794 ordered_query0061 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0700 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 0 47 41 20 2 17 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4087 ordered_query3190
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0496 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 47 0 41 5 2 25 0 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4134 ordered_query0041 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0700 (by decide +kernel) )) scalar065_10)

theorem coefficient_1947_0114 :
    rowColumnCheck integerGrams directData pair1947 114 = true :=
  row_decoded_column integerGrams directData pair1947 pair0114 114 pair_query0114.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1947 pair0114 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1947 pair0114 41 61 1 48 0 0 0 0 0 pair_query1947.permutations pair_query0114.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1947 pair0114 1947 114 17 1 14 1 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1947 pair_query0114 holo_map017 holo_dim1 holo_nums1 entry_holo1_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    1 48 61 13 3 11 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2748 ordered_query3277 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 48 1 61 28 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2795 ordered_query0128 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 1 48 41 28 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4088 ordered_query3257 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 48 1 41 13 3 17 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4135 ordered_query0108 mixed_map013
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_1947_0180 :
    rowColumnCheck integerGrams directData pair1947 180 = true :=
  row_decoded_column integerGrams directData pair1947 pair0180 180 pair_query0180.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1947 pair0180 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1947 pair0180 41 61 2 49 0 0 0 0 0 pair_query1947.permutations pair_query0180.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1947 pair0180 1947 180 17 1 14 2 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1947 pair_query0180 holo_map017 holo_dim1 holo_nums1 entry_holo1_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    2 49 61 141 3 11 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2749 ordered_query3344 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 49 2 61 156 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2796 ordered_query0195 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 2 49 41 156 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4089 ordered_query3324 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 49 2 41 141 3 17 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4136 ordered_query0175 mixed_map141
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_1947_0245 :
    rowColumnCheck integerGrams directData pair1947 245 = true :=
  row_decoded_column integerGrams directData pair1947 pair0245 245 pair_query0245.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1947 pair0245 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1947 pair0245 41 61 3 50 0 0 0 0 0 pair_query1947.permutations pair_query0245.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1947 pair0245 1947 245 17 1 14 3 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1947 pair_query0245 holo_map017 holo_dim1 holo_nums1 entry_holo1_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    3 50 61 133 3 11 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2750 ordered_query3411 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 50 3 61 148 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2797 ordered_query0262 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 3 50 41 148 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4090 ordered_query3391 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 50 3 41 133 3 17 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4137 ordered_query0242 mixed_map133
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_1947_0309 :
    rowColumnCheck integerGrams directData pair1947 309 = true :=
  row_decoded_column integerGrams directData pair1947 pair0309 309 pair_query0309.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1947 pair0309 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1947 pair0309 41 61 4 51 0 0 0 0 0 pair_query1947.permutations pair_query0309.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1947 pair0309 1947 309 17 1 14 4 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1947 pair_query0309 holo_map017 holo_dim1 holo_nums1 entry_holo1_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    4 51 61 1 1 14 24 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2751 ordered_query3478 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0584 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 51 4 61 16 1 34 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2798 ordered_query0329 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1364 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 4 51 41 16 1 14 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4091 ordered_query3458
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0584 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 51 4 41 1 1 34 4 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4138 ordered_query0309 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1364 (by decide +kernel) )) scalar065_10)

theorem coefficient_1947_0552 :
    rowColumnCheck integerGrams directData pair1947 552 = true :=
  row_decoded_column integerGrams directData pair1947 pair0552 552 pair_query0552.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1947 pair0552 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1947 pair0552 41 61 8 52 0 0 0 0 0 pair_query1947.permutations pair_query0552.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1947 pair0552 1947 552 17 1 14 5 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1947 pair_query0552 holo_map017 holo_dim1 holo_nums1 entry_holo1_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    8 52 61 65 2 19 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2755 ordered_query3545 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0554 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 52 8 61 80 2 27 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2799 ordered_query0597 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0764 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 8 52 41 80 2 19 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4095 ordered_query3525
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0554 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 52 8 41 65 2 27 8 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4139 ordered_query0577 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0764 (by decide +kernel) )) scalar065_10)

theorem coefficient_1947_0779 :
    rowColumnCheck integerGrams directData pair1947 779 = true :=
  row_decoded_column integerGrams directData pair1947 pair0779 779 pair_query0779.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1947 pair0779 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1947 pair0779 41 61 12 53 0 0 0 0 0 pair_query1947.permutations pair_query0779.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1947 pair0779 1947 779 17 1 14 6 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1947 pair_query0779 holo_map017 holo_dim1 holo_nums1 entry_holo1_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    12 53 61 69 2 18 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2759 ordered_query3612 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0527 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 53 12 61 84 2 26 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2800 ordered_query0865 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0737 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 12 53 41 84 2 18 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4099 ordered_query3592
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0527 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 53 12 41 69 2 26 9 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4140 ordered_query0845 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0737 (by decide +kernel) )) scalar065_10)

theorem coefficient_1947_0990 :
    rowColumnCheck integerGrams directData pair1947 990 = true :=
  row_decoded_column integerGrams directData pair1947 pair0990 990 pair_query0990.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1947 pair0990 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1947 pair0990 41 61 16 54 0 0 0 0 0 pair_query1947.permutations pair_query0990.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1947 pair0990 1947 990 17 1 14 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1947 pair_query0990 holo_map017 holo_dim1 holo_nums1 entry_holo1_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    16 54 61 7 3 8 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2763 ordered_query3679 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0159 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 54 16 61 22 3 16 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2801 ordered_query1133 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0289 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 16 54 41 22 3 8 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4103 ordered_query3659
    First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 54 16 41 7 3 16 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4141 ordered_query1113 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0289 (by decide +kernel) )) scalar065_10)

theorem coefficient_1947_1320 :
    rowColumnCheck integerGrams directData pair1947 1320 = true :=
  row_decoded_column integerGrams directData pair1947 pair1320 1320 pair_query1320.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1947 pair1320 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1947 pair1320 41 61 23 55 0 0 0 0 0 pair_query1947.permutations pair_query1320.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1947 pair1320 1947 1320 17 1 14 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1947 pair_query1320 holo_map017 holo_dim1 holo_nums1 entry_holo1_0288 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    41 23 55 61 39 3 8 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2770 ordered_query3746 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0159 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 55 23 61 54 3 16 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2802 ordered_query1602 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0289 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 23 55 41 54 3 8 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4110 ordered_query3726
    First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 55 23 41 39 3 16 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4142 ordered_query1582 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0289 (by decide +kernel) )) scalar065_10)

theorem coefficient_1947_1601 :
    rowColumnCheck integerGrams directData pair1947 1601 = true :=
  row_decoded_column integerGrams directData pair1947 pair1601 1601 pair_query1601.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1947 pair1601 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1947 pair1601 41 61 30 56 0 0 0 0 0 pair_query1947.permutations pair_query1601.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1947 pair1601 1947 1601 17 1 14 9 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1947 pair_query1601 holo_map017 holo_dim1 holo_nums1 entry_holo1_0289 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    41 30 56 61 37 3 8 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2777 ordered_query3813 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0159 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 56 30 61 52 3 16 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2803 ordered_query2071 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0289 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 30 56 41 52 3 8 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4117 ordered_query3793
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 56 30 41 37 3 16 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4143 ordered_query2051 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0289 (by decide +kernel) )) scalar065_10)

theorem coefficient_1947_1833 :
    rowColumnCheck integerGrams directData pair1947 1833 = true :=
  row_decoded_column integerGrams directData pair1947 pair1833 1833 pair_query1833.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1947 pair1833 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1947 pair1833 41 61 37 57 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query1947.permutations
    pair_query1833.permutations (row_hnum_of_cached_queries integerGrams directData pair1947 pair1833 1947 1833 17 1 14 10 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query1947 pair_query1833 holo_map017 holo_dim1 holo_nums1 entry_holo1_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 37 57 61 4 1 17 9 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query2784 ordered_query3880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0689 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 57 37 61 21 2 21 20 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query2804 ordered_query2540 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0608 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 37 57 41 21 2 25 24 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query4124 ordered_query3860 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0724 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 61 57 37 41 4 1 19 7 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query4144 ordered_query2520 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0767 (by decide +kernel) )) scalar065_11)

theorem coefficient_1947_1863 :
    rowColumnCheck integerGrams directData pair1947 1863 = true :=
  row_decoded_column integerGrams directData pair1947 pair1863 1863 pair_query1863.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1947 pair1863 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1947 pair1863 41 61 38 58 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1947.permutations
    pair_query1863.permutations (row_hnum_of_cached_queries integerGrams directData pair1947 pair1863 1947 1863 17 1 14 11 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1947 pair_query1863 holo_map017 holo_dim1 holo_nums1 entry_holo1_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 38 58 61 12 2 14 7 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2785 ordered_query3947 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0399 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 58 38 61 29 3 15 14 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2805 ordered_query2607 mixed_map029
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 38 58 41 29 3 17 16 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4125 ordered_query3927 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 61 58 38 41 12 2 16 5 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4145 ordered_query2587 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0453 (by decide +kernel) )) scalar065_12)

theorem coefficient_1947_1892 :
    rowColumnCheck integerGrams directData pair1947 1892 = true :=
  row_decoded_column integerGrams directData pair1947 pair1892 1892 pair_query1892.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1947 pair1892 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1947 pair1892 41 61 39 59 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1947.permutations
    pair_query1892.permutations (row_hnum_of_cached_queries integerGrams directData pair1947 pair1892 1947 1892 17 1 14 12 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1947 pair_query1892 holo_map017 holo_dim1 holo_nums1 entry_holo1_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 39 59 61 140 2 14 7 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2786 ordered_query4014 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0399 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 59 39 61 157 3 15 14 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2806 ordered_query2674 mixed_map157
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 39 59 41 157 3 17 16 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4126 ordered_query3994 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 61 59 39 41 140 2 16 5 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4146 ordered_query2654 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0453 (by decide +kernel) )) scalar065_12)

theorem coefficient_1947_1920 :
    rowColumnCheck integerGrams directData pair1947 1920 = true :=
  row_decoded_column integerGrams directData pair1947 pair1920 1920 pair_query1920.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1947 pair1920 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1947 pair1920 41 61 40 60 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1947.permutations
    pair_query1920.permutations (row_hnum_of_cached_queries integerGrams directData pair1947 pair1920 1947 1920 17 1 14 13 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1947 pair_query1920 holo_map017 holo_dim1 holo_nums1 entry_holo1_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 40 60 61 132 2 14 7 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2787 ordered_query4081 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0399 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 60 40 61 149 3 15 14 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2807 ordered_query2741 mixed_map149
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 40 60 41 149 3 17 16 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4127 ordered_query4061 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 61 60 40 41 132 2 16 5 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4147 ordered_query2721 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0453 (by decide +kernel) )) scalar065_12)

theorem coefficient_1947_1947 :
    rowColumnCheck integerGrams directData pair1947 1947 = true :=
  row_decoded_column integerGrams directData pair1947 pair1947 1947 pair_query1947.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1947 pair1947 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1947
    pair1947 41 61 41 61 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query1947.permutations pair_query1947.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1947 pair1947 1947 1947 17 1 14 14 20 (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query1947 pair_query1947 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 41 61 61 0 0 41 61 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query2788 ordered_query4148 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2808 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 61
    41 61 17 1 24 24 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query2808 ordered_query2808 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0984 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 41 61 41 17 1 34 34 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080
    IntegerQuarticData.mixed1 ordered_query4128 ordered_query4128 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1394 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 61 41 41 0 0 61 41 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query4148 ordered_query2788 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4128 (by decide +kernel) )) scalar065_14)

theorem coefficient_1947_1973 :
    rowColumnCheck integerGrams directData pair1947 1973 = true :=
  row_decoded_column integerGrams directData pair1947 pair1973 1973 pair_query1973.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1947 pair1973 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1947 pair1973 41 61 42 62 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1947.permutations
    pair_query1973.permutations (row_hnum_of_cached_queries integerGrams directData pair1947 pair1973 1947 1973 17 1 14 15 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1947
    pair_query1973 holo_map017 holo_dim1 holo_nums1 entry_holo1_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 42 62 61 64 1 37 29 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query2789 ordered_query4215 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1509 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    62 42 61 81 2 23 22 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query2809 ordered_query2875 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0666 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 42 62 41 81 2 27 26 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query4129
    ordered_query4195 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0782 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 62 42 41 64 1 39 27 40 (-1) (-1)
    22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query4149 ordered_query2855 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1587
    (by decide +kernel) )) scalar065_13)

theorem coefficient_1947_1998 :
    rowColumnCheck integerGrams directData pair1947 1998 = true :=
  row_decoded_column integerGrams directData pair1947 pair1998 1998 pair_query1998.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1947 pair1998 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1947 pair1998 41 61 43 63 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1947.permutations
    pair_query1998.permutations (row_hnum_of_cached_queries integerGrams directData pair1947 pair1998 1947 1998 17 1 14 16 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1947
    pair_query1998 holo_map017 holo_dim1 holo_nums1 entry_holo1_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 43 63 61 68 1 27 39 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query2790 ordered_query4282 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    63 43 61 85 2 22 23 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query2810 ordered_query2942 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0639 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 43 63 41 85 2 26 27 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query4130
    ordered_query4262 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0755 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 63 43 41 68 1 29 37 40 (-1) (-1)
    22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query4150 ordered_query2922 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1197
    (by decide +kernel) )) scalar065_13)

theorem coefficient_1947_2022 :
    rowColumnCheck integerGrams directData pair1947 2022 = true :=
  row_decoded_column integerGrams directData pair1947 pair2022 2022 pair_query2022.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1947 pair2022 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1947 pair2022 41 61 44 64 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1947.permutations
    pair_query2022.permutations (row_hnum_of_cached_queries integerGrams directData pair1947 pair2022 1947 2022 17 1 14 17 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1947 pair_query2022 holo_map017 holo_dim1 holo_nums1 entry_holo1_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 44 64 61 6 2 5 16 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2791 ordered_query4349 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0156 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 64 44 61 23 3 14 15 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2811 ordered_query3009 mixed_map023
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0267 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 44 64 41 23 3 16 17 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4131 ordered_query4329 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0305 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 61 64 44 41 6 2 7 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4151 ordered_query2989 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0210 (by decide +kernel) )) scalar065_12)

theorem coefficient_1947_2045 :
    rowColumnCheck integerGrams directData pair1947 2045 = true :=
  row_decoded_column integerGrams directData pair1947 pair2045 2045 pair_query2045.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1947 pair2045 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1947 pair2045 41 61 45 65 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1947.permutations
    pair_query2045.permutations (row_hnum_of_cached_queries integerGrams directData pair1947 pair2045 1947 2045 17 1 14 18 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1947 pair_query2045 holo_map017 holo_dim1 holo_nums1 entry_holo1_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 45 65 61 38 2 5 16 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2792 ordered_query4416 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0156 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 65 45 61 55 3 14 15 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2812 ordered_query3076 mixed_map055
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0267 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 45 65 41 55 3 16 17 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4132 ordered_query4396 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0305 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 61 65 45 41 38 2 7 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4152 ordered_query3056 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0210 (by decide +kernel) )) scalar065_12)

theorem coefficient_1947_2067 :
    rowColumnCheck integerGrams directData pair1947 2067 = true :=
  row_decoded_column integerGrams directData pair1947 pair2067 2067 pair_query2067.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1947 pair2067 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1947 pair2067 41 61 46 66 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1947.permutations
    pair_query2067.permutations (row_hnum_of_cached_queries integerGrams directData pair1947 pair2067 1947 2067 17 1 14 19 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1947 pair_query2067 holo_map017 holo_dim1 holo_nums1 entry_holo1_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 46 66 61 36 2 5 16 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2793 ordered_query4483 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0156 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 66 46 61 53 3 14 15 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2813 ordered_query3143
    First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0267 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 46 66 41 53 3 16 17 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4133 ordered_query4463 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 66 46 41 36 2 7 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4153
    ordered_query3123 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0210 (by decide +kernel) )) scalar065_12)

theorem coefficient_1948_0053 :
    rowColumnCheck integerGrams directData pair1948 53 = true :=
  row_decoded_column integerGrams directData pair1948 pair0053 53 pair_query0053.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1948 pair0053 23865452385123749400000000000 0 4 ((-43959003320686355992444273920) +
    ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1948 pair0053 41 62 0 53 (-43959003320686355992444273920) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) pair_query1948.permutations
    pair_query0053.permutations (row_hnum_of_cached_queries integerGrams directData pair1948 pair0053 1948 53 81 2 13 0 14 1 1 (-43959003320686355992444273920) (-43959003320686355992444273920) _ _ IntegerQuarticData.holo2 pair_query1948
    pair_query0053 holo_map081 holo_dim2 holo_nums2 entry_holo2_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 0 53 62 5 2 17 23 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query2747 ordered_query3613 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0499 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    53 0 62 84 2 26 0 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query2800 ordered_query0062 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0728 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 0 53 41 84 2 17 23 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query4154 ordered_query3592 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0499 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 62 53 0 41 5 2 26 0 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query4207 ordered_query0041 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0728 (by decide +kernel) )) scalar056_10)

theorem coefficient_1948_0310 :
    rowColumnCheck integerGrams directData pair1948 310 = true :=
  row_decoded_column integerGrams directData pair1948 pair0310 310 pair_query0310.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1948 pair0310 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1948 pair0310 41 62 4 52 0 0 0 0 0 pair_query1948.permutations pair_query0310.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1948 pair0310 1948 310 81 2 13 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1948 pair_query0310 holo_map081 holo_dim2 holo_nums2 entry_holo2_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    4 52 62 1 1 14 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2751 ordered_query3546 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0585 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 52 4 62 80 2 27 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2799 ordered_query0330 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0765 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 4 52 41 80 2 18 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4158 ordered_query3525
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0526 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 52 4 41 1 1 35 4 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4206 ordered_query0309 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1404 (by decide +kernel) )) scalar065_10)

theorem coefficient_1948_0551 :
    rowColumnCheck integerGrams directData pair1948 551 = true :=
  row_decoded_column integerGrams directData pair1948 pair0551 551 pair_query0551.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1948 pair0551 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1948 pair0551 41 62 8 51 0 0 0 0 0 pair_query1948.permutations pair_query0551.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1948 pair0551 1948 551 81 2 13 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1948 pair_query0551 holo_map081 holo_dim2 holo_nums2 entry_holo2_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    8 51 62 65 2 19 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2755 ordered_query3479 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0555 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 51 8 62 16 1 34 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2798 ordered_query0598 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1365 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 8 51 41 16 1 15 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4162 ordered_query3458
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0624 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 51 8 41 65 2 26 8 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4205 ordered_query0577 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0736 (by decide +kernel) )) scalar065_10)

theorem coefficient_1948_0773 :
    rowColumnCheck integerGrams directData pair1948 773 = true :=
  row_decoded_column integerGrams directData pair1948 pair0773 773 pair_query0773.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1948 pair0773 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1948
    pair0773 41 62 12 47 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query1948.permutations pair_query0773.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1948 pair0773 1948 773 81 2 13 1 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query1948 pair_query0773 holo_map081
    holo_dim2 holo_nums2 entry_holo2_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 12 47 62 69 2 18 20 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query2759 ordered_query3211 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0524 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 47 12 62 20 2 25 9 28
    (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2794 ordered_query0866 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0709 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 12 47 41 20 2 18 20 28 1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query4166
    ordered_query3190 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0524 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 47 12 41 69 2 25 9 28
    1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query4201 ordered_query0845 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0709
    (by decide +kernel) )) scalar056_00)

theorem coefficient_1948_0828 :
    rowColumnCheck integerGrams directData pair1948 828 = true :=
  row_decoded_column integerGrams directData pair1948 pair0828 828 pair_query0828.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1948 pair0828 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1948
    pair0828 41 62 13 48 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1948.permutations pair_query0828.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1948 pair0828 1948 828 81 2 13 2 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1948 pair_query0828 holo_map081 holo_dim2
    holo_nums2 entry_holo2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 13 48 62 77 3 12 14 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query2760 ordered_query3278 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 48 13 62 28 3 17 6 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2795 ordered_query0933 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 13 48 41 28 3 12 14 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4167 ordered_query3257
    mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 48 13 41 77 3 17 6 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4202 ordered_query0912 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312 (by decide +kernel) )) scalar063_01)

theorem coefficient_1948_0882 :
    rowColumnCheck integerGrams directData pair1948 882 = true :=
  row_decoded_column integerGrams directData pair1948 pair0882 882 pair_query0882.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1948 pair0882 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1948
    pair0882 41 62 14 49 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1948.permutations pair_query0882.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1948 pair0882 1948 882 81 2 13 3 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1948 pair_query0882 holo_map081 holo_dim2
    holo_nums2 entry_holo2_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 14 49 62 205 3 12 14 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query2761 ordered_query3345 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 49 14 62 156 3 17 6 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2796 ordered_query1000 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 14 49 41 156 3 12 14 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4168 ordered_query3324
    mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 49 14 41 205 3 17 6 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4203 ordered_query0979 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1948_0935 :
    rowColumnCheck integerGrams directData pair1948 935 = true :=
  row_decoded_column integerGrams directData pair1948 pair0935 935 pair_query0935.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1948 pair0935 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1948
    pair0935 41 62 15 50 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1948.permutations pair_query0935.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1948 pair0935 1948 935 81 2 13 4 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1948 pair_query0935 holo_map081 holo_dim2
    holo_nums2 entry_holo2_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 15 50 62 197 3 12 14 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query2762 ordered_query3412 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 50 15 62 148 3 17 6 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2797 ordered_query1067 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 15 50 41 148 3 12 14 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4169 ordered_query3391
    mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 50 15 41 197 3 17 6 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4204 ordered_query1046 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1948_1275 :
    rowColumnCheck integerGrams directData pair1948 1275 = true :=
  row_decoded_column integerGrams directData pair1948 pair1275 1275 pair_query1275.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1948 pair1275 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1948
    pair1275 41 62 22 54 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1948.permutations pair_query1275.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1948 pair1275 1948 1275 81 2 13 5 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1948 pair_query1275 holo_map081
    holo_dim2 holo_nums2 entry_holo2_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 22 54 62 71 3 9 15 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query2769 ordered_query3680 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 54 22 62 22 3 16 4 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2801 ordered_query1536 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 22 54 41 22 3 9 15 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4176
    ordered_query3659 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 54 22 41 71 3 16 4 18
    1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4208 ordered_query1515 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0292
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1948_1563 :
    rowColumnCheck integerGrams directData pair1948 1563 = true :=
  row_decoded_column integerGrams directData pair1948 pair1563 1563 pair_query1563.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1948 pair1563 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1948
    pair1563 41 62 29 55 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1948.permutations pair_query1563.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1948 pair1563 1948 1563 81 2 13 6 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1948 pair_query1563 holo_map081
    holo_dim2 holo_nums2 entry_holo2_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 29 55 62 103 3 9 15 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query2776 ordered_query3747 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 55 29 62 54 3 16 4 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2802 ordered_query2005 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 29 55 41 54 3 9 15 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4183
    ordered_query3726 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 55 29 41 103 3 16 4
    18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4209 ordered_query1984 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0292
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1948_1802 :
    rowColumnCheck integerGrams directData pair1948 1802 = true :=
  row_decoded_column integerGrams directData pair1948 pair1802 1802 pair_query1802.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1948 pair1802 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1948
    pair1802 41 62 36 56 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1948.permutations pair_query1802.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1948 pair1802 1948 1802 81 2 13 7 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1948 pair_query1802 holo_map081
    holo_dim2 holo_nums2 entry_holo2_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 36 56 62 101 3 9 15 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query2783 ordered_query3814 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 56
    36 62 52 3 16 4 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2803 ordered_query2474 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 36 56 41 52 3 9 15 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920
    IntegerQuarticData.mixed3 ordered_query4190 ordered_query3793 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0177 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 62 56 36 41 101 3 16 4 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4210 ordered_query2453 First066Data.first066_mixed_map101
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0292 (by decide +kernel) )) scalar063_01)

theorem coefficient_1948_1839 :
    rowColumnCheck integerGrams directData pair1948 1839 = true :=
  row_decoded_column integerGrams directData pair1948 pair1839 1839 pair_query1839.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1948 pair1839 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1948 pair1839 41 62 37 63 0 0 0 0 0 pair_query1948.permutations pair_query1839.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1948 pair1839 1948 1839 81 2 13 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1948 pair_query1839 holo_map081 holo_dim2 holo_nums2 entry_holo2_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    41 37 63 62 4 1 17 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2784 ordered_query4283 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0719 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 63 37 62 85 2 22 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2810 ordered_query2541 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0636 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 37 63 41 85 2 25 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4191 ordered_query4262 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0727 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 63 37 41 4 1 29 7 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4217 ordered_query2520 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1167 (by decide +kernel) )) scalar065_10)

theorem coefficient_1948_1948 :
    rowColumnCheck integerGrams directData pair1948 1948 = true :=
  row_decoded_column integerGrams directData pair1948 pair1948 1948 pair_query1948.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1948 pair1948 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1948
    pair1948 41 62 41 62 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query1948.permutations pair_query1948.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1948 pair1948 1948 1948 81 2 13 13 14 1 1 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query1948 pair_query1948 holo_map081
    holo_dim2 holo_nums2 entry_holo2_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 41 62 62 0 0 41 62 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query2788 ordered_query4216 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2809 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 62
    41 62 81 2 23 23 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query2809 ordered_query2809 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0667 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 41 62 41 81 2 26 26 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query4195
    ordered_query4195 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0754 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 62 41 41 0 0 62 41 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query4216 ordered_query2788 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4195 (by decide +kernel) )) scalar056_15)

theorem coefficient_1948_1972 :
    rowColumnCheck integerGrams directData pair1948 1972 = true :=
  row_decoded_column integerGrams directData pair1948 pair1972 1972 pair_query1972.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1948 pair1972 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1948 pair1972 41 62 42 61 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query1948.permutations
    pair_query1972.permutations (row_hnum_of_cached_queries integerGrams directData pair1948 pair1972 1948 1972 81 2 13 12 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query1948
    pair_query1972 holo_map081 holo_dim2 holo_nums2 entry_holo2_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 42 61 62 64 1 37 39 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2789 ordered_query4149 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1519 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 61 42 62 17 1 24 25 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2808 ordered_query2876
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0985 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 42 61 41 17 1 35 34 40 (-1) (-1)
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query4196 ordered_query4128 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1434 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 61 42 41 64 1 29 27 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query4215
    ordered_query2855 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1187 (by decide +kernel) )) scalar056_11)

theorem coefficient_1948_1992 :
    rowColumnCheck integerGrams directData pair1948 1992 = true :=
  row_decoded_column integerGrams directData pair1948 pair1992 1992 pair_query1992.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1948 pair1992 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1948 pair1992 41 62 43 57 0 0 0 0 0 pair_query1948.permutations pair_query1992.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1948 pair1992 1948 1992 81 2 13 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1948 pair_query1992 holo_map081 holo_dim2 holo_nums2 entry_holo2_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    41 43 57 62 68 1 27 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2790 ordered_query3881 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1089 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 57 43 62 21 2 21 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2804 ordered_query2943 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0611 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 43 57 41 21 2 26 24 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4197 ordered_query3860 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0752 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 57 43 41 68 1 19 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1
    ordered_query4211 ordered_query2922 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0797 (by decide +kernel) )) scalar065_10)

theorem coefficient_1949_0052 :
    rowColumnCheck integerGrams directData pair1949 52 = true :=
  row_decoded_column integerGrams directData pair1949 pair0052 52 pair_query0052.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1949 pair0052 23865452385123749400000000000 0 (-4) (43959003320686355992444273920 +
    (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1949
    pair0052 41 63 0 52 43959003320686355992444273920 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 pair_query1949.permutations pair_query0052.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1949 pair0052 1949 52 85 2 12 0 14 1 1 43959003320686355992444273920 43959003320686355992444273920 _ _ IntegerQuarticData.holo2 pair_query1949 pair_query0052 holo_map085 holo_dim2
    holo_nums2 entry_holo2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 0 52 63 5 2 17 22 28 1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query2747
    ordered_query3547 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 52 0 63 80 2 27 0 28 1 1
    12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query2799 ordered_query0063 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0756 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 0 52 41 80 2 17 22 28 1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query4221
    ordered_query3525 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 52 0 41 5 2 27 0 28 1
    1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query4273 ordered_query0041 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0756
    (by decide +kernel) )) scalar056_04)

theorem coefficient_1949_0311 :
    rowColumnCheck integerGrams directData pair1949 311 = true :=
  row_decoded_column integerGrams directData pair1949 pair0311 311 pair_query0311.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1949 pair0311 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1949 pair0311 41 63 4 53 0 0 0 0 0 pair_query1949.permutations pair_query0311.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1949 pair0311 1949 311 85 2 12 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1949 pair_query0311 holo_map085 holo_dim2 holo_nums2 entry_holo2_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    4 53 63 1 1 14 26 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2751 ordered_query3614 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0586 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 53 4 63 84 2 26 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2800 ordered_query0331 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0736 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 4 53 41 84 2 19 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4225 ordered_query3592
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0555 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 53 4 41 1 1 36 4 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4274 ordered_query0309 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1444 (by decide +kernel) )) scalar065_10)

theorem coefficient_1949_0547 :
    rowColumnCheck integerGrams directData pair1949 547 = true :=
  row_decoded_column integerGrams directData pair1949 pair0547 547 pair_query0547.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1949 pair0547 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1949 pair0547 41 63 8 47 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query1949.permutations
    pair_query0547.permutations (row_hnum_of_cached_queries integerGrams directData pair1949 pair0547 1949 547 85 2 12 1 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query1949
    pair_query0547 holo_map085 holo_dim2 holo_nums2 entry_holo2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 8 47 63 65 2 19 20 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query2755 ordered_query3212 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0552 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    47 8 63 20 2 25 8 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query2794 ordered_query0599 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0708 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 8 47 41 20 2 19 20 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query4229 ordered_query3190 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0552 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 63 47 8 41 65 2 25 8 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query4268 ordered_query0577 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0708 (by decide +kernel) )) scalar056_12)

theorem coefficient_1949_0606 :
    rowColumnCheck integerGrams directData pair1949 606 = true :=
  row_decoded_column integerGrams directData pair1949 pair0606 606 pair_query0606.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1949 pair0606 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1949 pair0606 41 63 9 48 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1949.permutations
    pair_query0606.permutations (row_hnum_of_cached_queries integerGrams directData pair1949 pair0606 1949 606 85 2 12 2 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1949
    pair_query0606 holo_map085 holo_dim2 holo_nums2 entry_holo2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 9 48 63 73 3 13 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2756 ordered_query3279 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    48 9 63 28 3 17 5 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2795 ordered_query0666 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0311 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 9 48 41 28 3 13 14 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4230
    ordered_query3257 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 48 9 41 73 3 17 5 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4269 ordered_query0644 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311
    (by decide +kernel) )) scalar063_02)

theorem coefficient_1949_0664 :
    rowColumnCheck integerGrams directData pair1949 664 = true :=
  row_decoded_column integerGrams directData pair1949 pair0664 664 pair_query0664.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1949 pair0664 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1949 pair0664 41 63 10 49 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1949.permutations
    pair_query0664.permutations (row_hnum_of_cached_queries integerGrams directData pair1949 pair0664 1949 664 85 2 12 3 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1949
    pair_query0664 holo_map085 holo_dim2 holo_nums2 entry_holo2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 10 49 63 201 3 13 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2757 ordered_query3346 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    49 10 63 156 3 17 5 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2796 ordered_query0733 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0311 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 10 49 41 156 3 13 14 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4231
    ordered_query3324 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 49 10 41 201 3 17 5 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4270 ordered_query0711 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311
    (by decide +kernel) )) scalar063_02)

theorem coefficient_1949_0721 :
    rowColumnCheck integerGrams directData pair1949 721 = true :=
  row_decoded_column integerGrams directData pair1949 pair0721 721 pair_query0721.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1949 pair0721 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1949 pair0721 41 63 11 50 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1949.permutations
    pair_query0721.permutations (row_hnum_of_cached_queries integerGrams directData pair1949 pair0721 1949 721 85 2 12 4 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1949
    pair_query0721 holo_map085 holo_dim2 holo_nums2 entry_holo2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 11 50 63 193 3 13 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2758 ordered_query3413 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    50 11 63 148 3 17 5 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2797 ordered_query0800 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0311 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 11 50 41 148 3 13 14 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4232
    ordered_query3391 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 50 11 41 193 3 17 5 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4271 ordered_query0778 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311
    (by decide +kernel) )) scalar063_02)

theorem coefficient_1949_0777 :
    rowColumnCheck integerGrams directData pair1949 777 = true :=
  row_decoded_column integerGrams directData pair1949 pair0777 777 pair_query0777.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1949 pair0777 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1949 pair0777 41 63 12 51 0 0 0 0 0 pair_query1949.permutations pair_query0777.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1949 pair0777 1949 777 85 2 12 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1949 pair_query0777 holo_map085 holo_dim2 holo_nums2 entry_holo2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    12 51 63 69 2 18 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2759 ordered_query3480 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0526 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 51 12 63 16 1 34 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2798 ordered_query0867 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1366 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 12 51 41 16 1 16 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4233 ordered_query3458
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0664 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 51 12 41 69 2 27 9 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4272 ordered_query0845 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0765 (by decide +kernel) )) scalar065_10)

theorem coefficient_1949_1230 :
    rowColumnCheck integerGrams directData pair1949 1230 = true :=
  row_decoded_column integerGrams directData pair1949 pair1230 1230 pair_query1230.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1949 pair1230 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1949 pair1230 41 63 21 54 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1949.permutations
    pair_query1230.permutations (row_hnum_of_cached_queries integerGrams directData pair1949 pair1230 1949 1230 85 2 12 5 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1949
    pair_query1230 holo_map085 holo_dim2 holo_nums2 entry_holo2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 21 54 63 67 3 10 15 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2768 ordered_query3681 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    54 21 63 22 3 16 3 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2801 ordered_query1470 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 21 54 41 22 3 10 15 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query4242 ordered_query3659 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0195 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 63 54 21 41 67 3 16 3 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4275 ordered_query1448 mixed_map067 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0291 (by decide +kernel) )) scalar063_02)

theorem coefficient_1949_1525 :
    rowColumnCheck integerGrams directData pair1949 1525 = true :=
  row_decoded_column integerGrams directData pair1949 pair1525 1525 pair_query1525.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1949 pair1525 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1949 pair1525 41 63 28 55 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1949.permutations
    pair_query1525.permutations (row_hnum_of_cached_queries integerGrams directData pair1949 pair1525 1949 1525 85 2 12 6 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1949
    pair_query1525 holo_map085 holo_dim2 holo_nums2 entry_holo2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 28 55 63 99 3 10 15 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2775 ordered_query3748 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    55 28 63 54 3 16 3 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2802 ordered_query1939 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 28 55 41 54 3 10 15 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query4249 ordered_query3726 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0195 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 63 55 28 41 99 3 16 3 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4276 ordered_query1917 mixed_map099 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0291 (by decide +kernel) )) scalar063_02)

theorem coefficient_1949_1771 :
    rowColumnCheck integerGrams directData pair1949 1771 = true :=
  row_decoded_column integerGrams directData pair1949 pair1771 1771 pair_query1771.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1949 pair1771 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1949 pair1771 41 63 35 56 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1949.permutations
    pair_query1771.permutations (row_hnum_of_cached_queries integerGrams directData pair1949 pair1771 1949 1771 85 2 12 7 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1949
    pair_query1771 holo_map085 holo_dim2 holo_nums2 entry_holo2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 35 56 63 97 3 10 15 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2782 ordered_query3815 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0195 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 41 56 35 63 52 3 16 3 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2803 ordered_query2408 First066Data.first066_mixed_map052
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 35 56 41 52 3 10 15 18 1 (-1) 11852506673156797882089775920
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4256 ordered_query3793 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0195 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 63 56 35 41 97 3 16 3 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4277 ordered_query2386
    First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0291 (by decide +kernel) )) scalar063_02)

theorem coefficient_1949_1838 :
    rowColumnCheck integerGrams directData pair1949 1838 = true :=
  row_decoded_column integerGrams directData pair1949 pair1838 1838 pair_query1838.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1949 pair1838 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1949 pair1838 41 63 37 62 0 0 0 0 0 pair_query1949.permutations pair_query1838.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1949 pair1838 1949 1838 85 2 12 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1949 pair_query1838 holo_map085 holo_dim2 holo_nums2 entry_holo2_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    41 37 62 63 4 1 17 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2784 ordered_query4217 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0709 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 62 37 63 81 2 23 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2809 ordered_query2542 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0664 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 37 62 41 81 2 25 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4258 ordered_query4195 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0726 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 62 37 41 4 1 39 7 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4283 ordered_query2520 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1567 (by decide +kernel) )) scalar065_10)

theorem coefficient_1949_1949 :
    rowColumnCheck integerGrams directData pair1949 1949 = true :=
  row_decoded_column integerGrams directData pair1949 pair1949 1949 pair_query1949.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1949 pair1949 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1949
    pair1949 41 63 41 63 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query1949.permutations pair_query1949.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1949 pair1949 1949 1949 85 2 12 12 14 1 1 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query1949 pair_query1949 holo_map085
    holo_dim2 holo_nums2 entry_holo2_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 41 63 63 0 0 41 63 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query2788 ordered_query4284 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2810 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 63
    41 63 85 2 22 22 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query2810 ordered_query2810 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0638 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 41 63 41 85 2 27 27 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query4262
    ordered_query4262 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0783 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 63 41 41 0 0 63 41 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query4284 ordered_query2788 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4262 (by decide +kernel) )) scalar056_15)

theorem coefficient_1949_1968 :
    rowColumnCheck integerGrams directData pair1949 1968 = true :=
  row_decoded_column integerGrams directData pair1949 pair1968 1968 pair_query1968.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1949 pair1968 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1949 pair1968 41 63 42 57 0 0 0 0 0 pair_query1949.permutations pair_query1968.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1949 pair1968 1949 1968 85 2 12 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1949 pair_query1968 holo_map085 holo_dim2 holo_nums2 entry_holo2_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    41 42 57 63 64 1 37 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2789 ordered_query3882 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1489 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 57 42 63 21 2 21 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2804 ordered_query2877 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0610 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 42 57 41 21 2 27 24 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4263 ordered_query3860 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0780 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 57 42 41 64 1 19 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1
    ordered_query4278 ordered_query2855 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0787 (by decide +kernel) )) scalar065_10)

theorem coefficient_1949_1996 :
    rowColumnCheck integerGrams directData pair1949 1996 = true :=
  row_decoded_column integerGrams directData pair1949 pair1996 1996 pair_query1996.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1949 pair1996 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1949 pair1996 41 63 43 61 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query1949.permutations
    pair_query1996.permutations (row_hnum_of_cached_queries integerGrams directData pair1949 pair1996 1949 1996 85 2 12 13 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query1949
    pair_query1996 holo_map085 holo_dim2 holo_nums2 entry_holo2_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 43 61 63 68 1 27 29 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2790 ordered_query4150 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1109 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 61 43 63 17 1 24 26 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2808 ordered_query2944
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0986 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 43 61 41 17 1 36 34 40 (-1) (-1)
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query4264 ordered_query4128 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1474 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 61 43 41 68 1 39 37 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query4282
    ordered_query2922 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1597 (by decide +kernel) )) scalar056_11)

theorem coefficient_1950_0312 :
    rowColumnCheck integerGrams directData pair1950 312 = true :=
  row_decoded_column integerGrams directData pair1950 pair0312 312 pair_query0312.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1950 pair0312 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1950 pair0312 41 64 4 54 0 0 0 0 0 pair_query1950.permutations pair_query0312.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1950 pair0312 1950 312 23 3 7 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1950 pair_query0312 holo_map023 holo_dim3 holo_nums3 entry_holo3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 4
    54 64 1 1 14 27 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2751 ordered_query3682 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0587 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 54 4 64 22 3 16 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2801 ordered_query0332 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0288 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 4 54 41 22 3 11 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4292 ordered_query3659
    First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0213 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 54 4 41 1 1 37 4 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4342 ordered_query0309 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1484 (by decide +kernel) )) scalar065_10)

theorem coefficient_1950_0987 :
    rowColumnCheck integerGrams directData pair1950 987 = true :=
  row_decoded_column integerGrams directData pair1950 pair0987 987 pair_query0987.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1950 pair0987 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1950 pair0987 41 64 16 51 0 0 0 0 0 pair_query1950.permutations pair_query0987.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1950 pair0987 1950 987 23 3 7 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1950 pair_query0987 holo_map023 holo_dim3 holo_nums3 entry_holo3_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    16 51 64 7 3 8 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2763 ordered_query3481 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0158 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 51 16 64 16 1 34 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2798 ordered_query1136 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1367 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 16 51 41 16 1 17 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4304 ordered_query3458
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0704 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 51 16 41 7 3 17 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4339 ordered_query1113 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0307 (by decide +kernel) )) scalar065_10)

theorem coefficient_1950_1177 :
    rowColumnCheck integerGrams directData pair1950 1177 = true :=
  row_decoded_column integerGrams directData pair1950 pair1177 1177 pair_query1177.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1950 pair1177 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1950 pair1177 41 64 20 47 0 0 0 0 0 pair_query1950.permutations pair_query1177.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1950 pair1177 1950 1177 23 3 7 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1950 pair_query1177 holo_map023 holo_dim3 holo_nums3 entry_holo3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    20 47 64 3 2 14 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2767 ordered_query3213 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0412 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 47 20 64 20 2 25 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2794 ordered_query1404 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0705 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 20 47 41 20 2 14 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4308 ordered_query3190
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0412 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 47 20 41 3 2 25 5 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4335 ordered_query1381 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0705 (by decide +kernel) )) scalar065_10)

theorem coefficient_1950_1229 :
    rowColumnCheck integerGrams directData pair1950 1229 = true :=
  row_decoded_column integerGrams directData pair1950 pair1229 1229 pair_query1229.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1950 pair1229 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1950
    pair1229 41 64 21 53 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1950.permutations pair_query1229.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1950 pair1229 1950 1229 23 3 7 3 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1950 pair_query1229 holo_map023
    holo_dim3 holo_nums3 entry_holo3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 21 53 64 67 3 10 14 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query2768 ordered_query3615 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 53 21 64 84 2 26 5 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2800 ordered_query1471 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0733 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 21 53 41 84 2 14 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4309
    ordered_query3592 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0415 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 53 21 41 67 3 17 3 18
    1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4341 ordered_query1448 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0309
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1950_1273 :
    rowColumnCheck integerGrams directData pair1950 1273 = true :=
  row_decoded_column integerGrams directData pair1950 pair1273 1273 pair_query1273.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1950 pair1273 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1950 pair1273 41 64 22 52 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1950.permutations
    pair_query1273.permutations (row_hnum_of_cached_queries integerGrams directData pair1950 pair1273 1950 1273 23 3 7 4 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1950
    pair_query1273 holo_map023 holo_dim3 holo_nums3 entry_holo3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 22 52 64 71 3 9 14 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2769 ordered_query3548 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    52 22 64 80 2 27 5 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2799 ordered_query1538 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0761 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 22 52 41 80 2 14 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query4310 ordered_query3525 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0414 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 64 52 22 41 71 3 17 4 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4340 ordered_query1515 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0310 (by decide +kernel) )) scalar056_01)

theorem coefficient_1950_1487 :
    rowColumnCheck integerGrams directData pair1950 1487 = true :=
  row_decoded_column integerGrams directData pair1950 pair1487 1487 pair_query1487.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1950 pair1487 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1950 pair1487 41 64 27 56 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1950.permutations
    pair_query1487.permutations (row_hnum_of_cached_queries integerGrams directData pair1950 pair1487 1950 1487 23 3 7 5 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1950
    pair_query1487 holo_map023 holo_dim3 holo_nums3 entry_holo3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 27 56 64 35 2 14 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2774 ordered_query3816 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0415 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 41 56 27 64 52 3 16 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2803 ordered_query1873 First066Data.first066_mixed_map052
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 27 56 41 52 3 13 15 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4315 ordered_query3793 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0249 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 56 27 41 35 2 26 5 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4344 ordered_query1850
    First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0733 (by decide +kernel) )) scalar056_02)

theorem coefficient_1950_1738 :
    rowColumnCheck integerGrams directData pair1950 1738 = true :=
  row_decoded_column integerGrams directData pair1950 pair1738 1738 pair_query1738.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1950 pair1738 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1950
    pair1738 41 64 34 55 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1950.permutations pair_query1738.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1950 pair1738 1950 1738 23 3 7 6 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1950 pair_query1738 holo_map023
    holo_dim3 holo_nums3 entry_holo3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 34 55 64 33 2 14 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query2781 ordered_query3749 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0414 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 55
    34 64 54 3 16 6 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2802 ordered_query2342 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 34 55 41 54 3 12 15 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query4322 ordered_query3726 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0231 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 64 55 34 41 33 2 27 5 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4343 ordered_query2319 First066Data.first066_mixed_map033
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0761 (by decide +kernel) )) scalar056_06)

theorem coefficient_1950_1950 :
    rowColumnCheck integerGrams directData pair1950 1950 = true :=
  row_decoded_column integerGrams directData pair1950 pair1950 1950 pair_query1950.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1950 pair1950 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1950
    pair1950 41 64 41 64 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1950.permutations pair_query1950.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1950 pair1950 1950 1950 23 3 7 7 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1950 pair_query1950 holo_map023
    holo_dim3 holo_nums3 entry_holo3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 41 64 64 0 0 41 64 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2788 ordered_query4352 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2811 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 64
    41 64 23 3 14 14 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2811 ordered_query2811 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 41 64 41 23 3 17 17 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query4329
    ordered_query4329 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 64 41 41 0 0 64 41 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4352 ordered_query2788 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4329 (by decide +kernel) )) scalar056_13)

theorem coefficient_1950_2019 :
    rowColumnCheck integerGrams directData pair1950 2019 = true :=
  row_decoded_column integerGrams directData pair1950 pair2019 2019 pair_query2019.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1950 pair2019 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1950
    pair2019 41 64 44 61 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1950.permutations pair_query2019.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1950 pair2019 1950 2019 23 3 7 8 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1950 pair_query2019
    holo_map023 holo_dim3 holo_nums3 entry_holo3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 44 61 64 6 2 5 7 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query2791 ordered_query4151 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 61 44 64 17 1 24 27 40
    (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2808 ordered_query3012 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0987 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 44 61 41 17 1 37 34 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4332
    ordered_query4128 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 61 44 41 6 2 16 14 28
    1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4349 ordered_query2989 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0462
    (by decide +kernel) )) scalar056_07)

theorem coefficient_1951_0313 :
    rowColumnCheck integerGrams directData pair1951 313 = true :=
  row_decoded_column integerGrams directData pair1951 pair0313 313 pair_query0313.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1951 pair0313 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1951 pair0313 41 65 4 55 0 0 0 0 0 pair_query1951.permutations pair_query0313.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1951 pair0313 1951 313 55 3 7 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1951 pair_query0313 holo_map055 holo_dim3 holo_nums3 entry_holo3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 4
    55 65 1 1 14 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2751 ordered_query3750 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0588 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 55 4 65 54 3 16 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2802 ordered_query0333 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0288 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 4 55 41 54 3 11 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4359 ordered_query3726
    First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0213 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 55 4 41 1 1 38 4 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4410 ordered_query0309 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1524 (by decide +kernel) )) scalar065_10)

theorem coefficient_1951_1186 :
    rowColumnCheck integerGrams directData pair1951 1186 = true :=
  row_decoded_column integerGrams directData pair1951 pair1186 1186 pair_query1186.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1951 pair1186 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1951
    pair1186 41 65 20 56 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1951.permutations pair_query1186.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1951 pair1186 1951 1186 55 3 7 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1951 pair_query1186
    holo_map055 holo_dim3 holo_nums3 entry_holo3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 20 56 65 3 2 14 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query2767 ordered_query3817 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0415 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 56
    20 65 52 3 16 6 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2803 ordered_query1405 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 20 56 41 52 3 12 15 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query4375 ordered_query3793 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0231 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 56 20 41 3 2 26 5 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4411 ordered_query1381 First066Data.first066_mixed_map003
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0733 (by decide +kernel) )) scalar056_06)

theorem coefficient_1951_1316 :
    rowColumnCheck integerGrams directData pair1951 1316 = true :=
  row_decoded_column integerGrams directData pair1951 pair1316 1316 pair_query1316.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1951 pair1316 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1951 pair1316 41 65 23 51 0 0 0 0 0 pair_query1951.permutations pair_query1316.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1951 pair1316 1951 1316 55 3 7 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1951 pair_query1316 holo_map055 holo_dim3 holo_nums3 entry_holo3_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    23 51 65 39 3 8 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2770 ordered_query3482 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0158 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 51 23 65 16 1 34 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2798 ordered_query1606 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1368 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 23 51 41 16 1 18 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4378 ordered_query3458
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0744 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 51 23 41 39 3 17 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4406 ordered_query1582 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0307 (by decide +kernel) )) scalar065_10)

theorem coefficient_1951_1478 :
    rowColumnCheck integerGrams directData pair1951 1478 = true :=
  row_decoded_column integerGrams directData pair1951 pair1478 1478 pair_query1478.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1951 pair1478 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1951 pair1478 41 65 27 47 0 0 0 0 0 pair_query1951.permutations pair_query1478.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1951 pair1478 1951 1478 55 3 7 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1951 pair_query1478 holo_map055 holo_dim3 holo_nums3 entry_holo3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    27 47 65 35 2 14 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2774 ordered_query3214 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0412 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 47 27 65 20 2 25 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2794 ordered_query1874 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0706 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 27 47 41 20 2 15 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4382 ordered_query3190
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0440 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 47 27 41 35 2 25 5 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4402 ordered_query1850 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0705 (by decide +kernel) )) scalar065_10)

theorem coefficient_1951_1523 :
    rowColumnCheck integerGrams directData pair1951 1523 = true :=
  row_decoded_column integerGrams directData pair1951 pair1523 1523 pair_query1523.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1951 pair1523 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1951
    pair1523 41 65 28 53 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1951.permutations pair_query1523.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1951 pair1523 1951 1523 55 3 7 3 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1951 pair_query1523 holo_map055
    holo_dim3 holo_nums3 entry_holo3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 28 53 65 99 3 10 14 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query2775 ordered_query3616 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 53 28 65 84 2 26 6 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2800 ordered_query1941 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0734 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 28 53 41 84 2 15 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4383
    ordered_query3592 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0443 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 53 28 41 99 3 17 3 18
    1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4408 ordered_query1917 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0309
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1951_1560 :
    rowColumnCheck integerGrams directData pair1951 1560 = true :=
  row_decoded_column integerGrams directData pair1951 pair1560 1560 pair_query1560.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1951 pair1560 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1951 pair1560 41 65 29 52 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1951.permutations
    pair_query1560.permutations (row_hnum_of_cached_queries integerGrams directData pair1951 pair1560 1951 1560 55 3 7 4 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1951
    pair_query1560 holo_map055 holo_dim3 holo_nums3 entry_holo3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 29 52 65 103 3 9 14 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2776 ordered_query3549 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    52 29 65 80 2 27 6 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2799 ordered_query2008 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0762 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 29 52 41 80 2 15 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query4384 ordered_query3525 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0442 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 52 29 41 103 3 17 4 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4407 ordered_query1984 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0310 (by decide +kernel) )) scalar056_01)

theorem coefficient_1951_1737 :
    rowColumnCheck integerGrams directData pair1951 1737 = true :=
  row_decoded_column integerGrams directData pair1951 pair1737 1737 pair_query1737.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1951 pair1737 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1951 pair1737 41 65 34 54 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1951.permutations
    pair_query1737.permutations (row_hnum_of_cached_queries integerGrams directData pair1951 pair1737 1951 1737 55 3 7 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1951
    pair_query1737 holo_map055 holo_dim3 holo_nums3 entry_holo3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 34 54 65 33 2 14 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2781 ordered_query3683 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0415 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 41 54 34 65 22 3 16 6 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2801 ordered_query2343 First066Data.first066_mixed_map022
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 34 54 41 22 3 12 15 18 1 (-1) 23290947369021169875057275970
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4389 ordered_query3659 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0231 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 65 54 34 41 33 2 26 5 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4409 ordered_query2319
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0733 (by decide +kernel) )) scalar056_02)

theorem coefficient_1951_1951 :
    rowColumnCheck integerGrams directData pair1951 1951 = true :=
  row_decoded_column integerGrams directData pair1951 pair1951 1951 pair_query1951.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1951 pair1951 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1951
    pair1951 41 65 41 65 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1951.permutations pair_query1951.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1951 pair1951 1951 1951 55 3 7 7 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1951 pair_query1951 holo_map055
    holo_dim3 holo_nums3 entry_holo3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 41 65 65 0 0 41 65 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2788 ordered_query4420 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2812 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 65
    41 65 55 3 14 14 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2812 ordered_query2812 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 41 65 41 55 3 17 17 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query4396
    ordered_query4396 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 65 41 41 0 0 65 41 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4420 ordered_query2788 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4396 (by decide +kernel) )) scalar056_13)

theorem coefficient_1951_2041 :
    rowColumnCheck integerGrams directData pair1951 2041 = true :=
  row_decoded_column integerGrams directData pair1951 pair2041 2041 pair_query2041.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1951 pair2041 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1951
    pair2041 41 65 45 61 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1951.permutations pair_query2041.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1951 pair2041 1951 2041 55 3 7 8 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1951 pair_query2041
    holo_map055 holo_dim3 holo_nums3 entry_holo3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 45 61 65 38 2 5 7 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query2792 ordered_query4152 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 61 45 65 17 1 24 28 40
    (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2808 ordered_query3080 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0988 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 45 61 41 17 1 38 34 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4400
    ordered_query4128 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1554 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 61 45 41 38 2 16 14
    28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4416 ordered_query3056 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0462
    (by decide +kernel) )) scalar056_07)

theorem coefficient_1952_0314 :
    rowColumnCheck integerGrams directData pair1952 314 = true :=
  row_decoded_column integerGrams directData pair1952 pair0314 314 pair_query0314.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1952 pair0314 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1952 pair0314 41 66 4 56 0 0 0 0 0 pair_query1952.permutations pair_query0314.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1952 pair0314 1952 314 53 3 7 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1952 pair_query0314 holo_map053 holo_dim3 holo_nums3 entry_holo3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 4
    56 66 1 1 14 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2751 ordered_query3818 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0589 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 56 4 66 52 3 16 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2803 ordered_query0334 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0288 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 4 56 41 52 3 11 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4426 ordered_query3793
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0213 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 56 4 41 1 1 39 4 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4478 ordered_query0309 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1564 (by decide +kernel) )) scalar065_10)

theorem coefficient_1952_1185 :
    rowColumnCheck integerGrams directData pair1952 1185 = true :=
  row_decoded_column integerGrams directData pair1952 pair1185 1185 pair_query1185.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1952 pair1185 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1952 pair1185 41 66 20 55 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1952.permutations
    pair_query1185.permutations (row_hnum_of_cached_queries integerGrams directData pair1952 pair1185 1952 1185 53 3 7 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1952
    pair_query1185 holo_map053 holo_dim3 holo_nums3 entry_holo3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 20 55 66 3 2 14 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2767 ordered_query3751 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0414 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 41 55 20 66 54 3 16 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2802 ordered_query1406 First066Data.first066_mixed_map054
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 20 55 41 54 3 13 15 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4442 ordered_query3726 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0249 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 55 20 41 3 2 27 5 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4477 ordered_query1381
    First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0761 (by decide +kernel) )) scalar056_02)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
