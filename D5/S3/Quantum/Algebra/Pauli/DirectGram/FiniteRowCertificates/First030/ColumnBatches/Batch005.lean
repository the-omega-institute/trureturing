/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First030/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First030/ColumnBatches/Batch005.coefficient_1599_1841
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart01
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

theorem coefficient_1599_1841 :
    rowColumnCheck integerGrams directData pair1599 1841 = true :=
  row_decoded_column integerGrams directData pair1599 pair1841 1841 pair_query1841.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1599 pair1841 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1599 pair1841 30 54 37 65 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query1599.permutations
    pair_query1841.permutations (row_hnum_of_cached_queries integerGrams directData pair1599 pair1841 1599 1841 51 2 9 10 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query1599
    pair_query1841 holo_map051 holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 37 65 54 33 2 1 26 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query2047 ordered_query4409 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 65 37 54 18 2 9 24 28 1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query2075 ordered_query2533 First066Data.first066_mixed_map018
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 37 65 30 18 2 21 18 28 (-1) 1 34242231940427512342629963675
    (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query3655 ordered_query4385 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0606 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 54 65 37 30 33 2 23 10 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query3683 ordered_query2509
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0654 (by decide +kernel) )) scalar047_00)

theorem coefficient_1599_2024 :
    rowColumnCheck integerGrams directData pair1599 2024 = true :=
  row_decoded_column integerGrams directData pair1599 pair2024 2024 pair_query2024.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1599 pair2024 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1599 pair2024 30 54 44 66 0 0 0 0 0 pair_query1599.permutations pair_query2024.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1599 pair2024 1599 2024 51 2 9 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1599 pair_query2024 holo_map051 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 44 66 54 35 2 9 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2054 ordered_query4476 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0279
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 66 44 54 16 1 9 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2076 ordered_query3002 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0397 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 44 66 30 16 1 27 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1
    ordered_query3662 ordered_query4452 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 66
    44 30 35 2 22 18 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3684 ordered_query2978 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel)
    )) scalar065_10)

theorem coefficient_1599_2037 :
    rowColumnCheck integerGrams directData pair1599 2037 = true :=
  row_decoded_column integerGrams directData pair1599 pair2037 2037 pair_query2037.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1599 pair2037 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1599
    pair2037 30 54 45 57 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query1599.permutations pair_query2037.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1599 pair2037 1599 2037 51 2 9 11 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query1599 pair_query2037
    holo_map051 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 45 57 54 3 2 9 24 28 1 1 34243527198477718498674462165 34243527198477718498674462165
    IntegerQuarticData.mixed2 ordered_query2055 ordered_query3873 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 57 45 54 48 2 1 26 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query2067 ordered_query3069 First066Data.first066_mixed_map048
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 45 57 30 48 2 23 10 28 1 1 8754044484232528676503037730
    8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query3663 ordered_query3849 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0654 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 54 57 45 30 3 2 21 18 28 1 1 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query3675 ordered_query3045
    First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0606 (by decide +kernel) )) scalar030_01)

theorem coefficient_1599_2065 :
    rowColumnCheck integerGrams directData pair1599 2065 = true :=
  row_decoded_column integerGrams directData pair1599 pair2065 2065 pair_query2065.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1599 pair2065 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1599 pair2065 30 54 46 64 0 0 0 0 0 pair_query1599.permutations pair_query2065.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1599 pair2065 1599 2065 51 2 9 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1599 pair_query2065 holo_map051 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 46 64 54 1 1 9 37 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2056 ordered_query4342 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0397 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 64 46 54 50 2 9 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2074 ordered_query3136 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 46 64 30 50 2 22 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3664 ordered_query4318
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 64 46 30 1 1 27 19 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3682 ordered_query3112 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1099 (by decide +kernel) )) scalar065_10)

theorem coefficient_1600_0054 :
    rowColumnCheck integerGrams directData pair1600 54 = true :=
  row_decoded_column integerGrams directData pair1600 pair0054 54 pair_query0054.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1600 pair0054 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1600 pair0054 30 55 0 54 0 0 0 0 0 pair_query1600.permutations pair_query0054.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1600 pair0054 1600 54 19 2 9 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1600 pair_query0054 holo_map019 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 0 54
    55 32 1 10 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2010 ordered_query3673 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0438 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 54 0 55 51 2 9 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2064 ordered_query0055 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 0 54 30 51 2 17 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3685 ordered_query3648
    First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 54 0 30 32 1 28 0 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3739 ordered_query0030 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1120 (by decide +kernel) )) scalar065_10)

theorem coefficient_1600_0983 :
    rowColumnCheck integerGrams directData pair1600 983 = true :=
  row_decoded_column integerGrams directData pair1600 pair0983 983 pair_query0983.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1600 pair0983 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1600 pair0983 30 55 16 47 0 0 0 0 0 pair_query1600.permutations pair_query0983.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1600 pair0983 1600 983 19 2 9 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1600 pair_query0983 holo_map019 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 16
    47 55 34 1 30 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2026 ordered_query3204 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1208 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 47 16 55 49 2 1 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2057 ordered_query1127 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 16 47 30 49 2 18 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3701 ordered_query3179
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 47 16 30 34 1 18 20 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query3732 ordered_query1102 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0740 (by decide +kernel) )) scalar065_10)

theorem coefficient_1600_1034 :
    rowColumnCheck integerGrams directData pair1600 1034 = true :=
  row_decoded_column integerGrams directData pair1600 pair1034 1034 pair_query1034.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1600 pair1034 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1600 pair1034 30 55 17 48 0 0 0 0 0 pair_query1600.permutations pair_query1034.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1600 pair1034 1600 1034 19 2 9 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1600 pair_query1034 holo_map019 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 17
    48 55 42 2 24 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2027 ordered_query3271 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0678 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 48 17 55 57 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2058 ordered_query1194 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 17 48 30 57 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3702 ordered_query3246
    First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 48 17 30 42 2 15 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3733 ordered_query1169 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0441 (by decide +kernel) )) scalar065_10)

theorem coefficient_1600_1084 :
    rowColumnCheck integerGrams directData pair1600 1084 = true :=
  row_decoded_column integerGrams directData pair1600 pair1084 1084 pair_query1084.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1600 pair1084 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1600 pair1084 30 55 18 49 0 0 0 0 0 pair_query1600.permutations pair_query1084.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1600 pair1084 1600 1084 19 2 9 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1600 pair_query1084 holo_map019 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 18
    49 55 170 2 24 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2028 ordered_query3338 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0678 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 49 18 55 185 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2059 ordered_query1261 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 18 49 30 185 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3703 ordered_query3313
    First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 49 18 30 170 2 15 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3734 ordered_query1236 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0441 (by decide +kernel) )) scalar065_10)

theorem coefficient_1600_1133 :
    rowColumnCheck integerGrams directData pair1600 1133 = true :=
  row_decoded_column integerGrams directData pair1600 pair1133 1133 pair_query1133.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1600 pair1133 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1600 pair1133 30 55 19 50 0 0 0 0 0 pair_query1600.permutations pair_query1133.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1600 pair1133 1600 1133 19 2 9 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1600 pair_query1133 holo_map019 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 19
    50 55 162 2 24 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2029 ordered_query3405 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0678 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 50 19 55 177 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2060 ordered_query1328 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 19 50 30 177 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3704 ordered_query3380
    First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 50 19 30 162 2 15 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3735 ordered_query1303 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0441 (by decide +kernel) )) scalar065_10)

theorem coefficient_1600_1181 :
    rowColumnCheck integerGrams directData pair1600 1181 = true :=
  row_decoded_column integerGrams directData pair1600 pair1181 1181 pair_query1181.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1600 pair1181 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1600 pair1181 30 55 20 51 0 0 0 0 0 pair_query1600.permutations pair_query1181.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1600 pair1181 1600 1181 19 2 9 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1600 pair_query1181 holo_map019 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 20
    51 55 38 2 24 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2030 ordered_query3472 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0678 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 51 20 55 53 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2061 ordered_query1395 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 20 51 30 53 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3705 ordered_query3447
    First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 51 20 30 38 2 15 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3736 ordered_query1370 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0441 (by decide +kernel) )) scalar065_10)

theorem coefficient_1600_1228 :
    rowColumnCheck integerGrams directData pair1600 1228 = true :=
  row_decoded_column integerGrams directData pair1600 pair1228 1228 pair_query1228.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1600 pair1228 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1600 pair1228 30 55 21 52 0 0 0 0 0 pair_query1600.permutations pair_query1228.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1600 pair1228 1600 1228 19 2 9 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1600 pair_query1228 holo_map019 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 21
    52 55 102 2 24 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2031 ordered_query3539 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0678 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 52 21 55 117 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2062 ordered_query1462 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 21 52 30 117 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3706 ordered_query3514
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 52 21 30 102 2 15 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3737 ordered_query1437 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0441 (by decide +kernel) )) scalar065_10)

theorem coefficient_1600_1274 :
    rowColumnCheck integerGrams directData pair1600 1274 = true :=
  row_decoded_column integerGrams directData pair1600 pair1274 1274 pair_query1274.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1600 pair1274 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1600 pair1274 30 55 22 53 0 0 0 0 0 pair_query1600.permutations pair_query1274.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1600 pair1274 1600 1274 19 2 9 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1600 pair_query1274 holo_map019 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 22
    53 55 98 2 24 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2032 ordered_query3606 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0678 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 53 22 55 113 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2063 ordered_query1529 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 22 53 30 113 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3707 ordered_query3581
    First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 53 22 30 98 2 15 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3738 ordered_query1504 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0441 (by decide +kernel) )) scalar065_10)

theorem coefficient_1600_1321 :
    rowColumnCheck integerGrams directData pair1600 1321 = true :=
  row_decoded_column integerGrams directData pair1600 pair1321 1321 pair_query1321.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1600 pair1321 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1600 pair1321 30 55 23 56 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query1600.permutations
    pair_query1321.permutations (row_hnum_of_cached_queries integerGrams directData pair1600 pair1321 1600 1321 19 2 9 8 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query1600
    pair_query1321 holo_map019 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 23 56 55 2 1 30 38 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query2033 ordered_query3807 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1238 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 56 23 55 17 1 9 8 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query2066 ordered_query1596 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0368 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 23 56 30 17 1 18 19 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query3708 ordered_query3782 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0739 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 55 56 23 30 2 1 28 20 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3741 ordered_query1571
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1140 (by decide +kernel) )) scalar030_02)

theorem coefficient_1600_1600 :
    rowColumnCheck integerGrams directData pair1600 1600 = true :=
  row_decoded_column integerGrams directData pair1600 pair1600 1600 pair_query1600.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1600 pair1600 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1600 pair1600 30 55 30 55 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query1600.permutations
    pair_query1600.permutations (row_hnum_of_cached_queries integerGrams directData pair1600 pair1600 1600 1600 19 2 9 9 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query1600
    pair_query1600 holo_map019 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 30 55 55 0 0 30 55 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query2040 ordered_query3740 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2065 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 55 30 55 19 2 9 9 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query2065 ordered_query2065 First066Data.first066_mixed_map019
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 30 55 30 19 2 18 18 28 1 1 63741653052967504025033587965
    63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query3715 ordered_query3715 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 55 55 30 30 0 0 55 30 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query3740 ordered_query2040
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3715 (by decide +kernel) )) scalar047_03)

theorem coefficient_1600_1840 :
    rowColumnCheck integerGrams directData pair1600 1840 = true :=
  row_decoded_column integerGrams directData pair1600 pair1840 1840 pair_query1840.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1600 pair1840 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1600
    pair1840 30 55 37 64 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query1600.permutations pair_query1840.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1600 pair1840 1600 1840 19 2 9 10 14 1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query1600 pair_query1840 holo_map019
    holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 37 64 55 33 2 1 27 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query2047 ordered_query4343 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 64
    37 55 50 2 9 24 28 (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query2074 ordered_query2534 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 37 64 30 50 2 21 18 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675
    IntegerQuarticData.mixed2 ordered_query3722 ordered_query4318 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0606 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 55 64 37 30 33 2 22 10 28 (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query3749 ordered_query2509 First066Data.first066_mixed_map033
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) )) scalar047_01)

theorem coefficient_1600_2015 :
    rowColumnCheck integerGrams directData pair1600 2015 = true :=
  row_decoded_column integerGrams directData pair1600 pair2015 2015 pair_query2015.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1600 pair2015 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1600 pair2015 30 55 44 57 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query1600.permutations
    pair_query2015.permutations (row_hnum_of_cached_queries integerGrams directData pair1600 pair2015 1600 2015 19 2 9 11 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query1600
    pair_query2015 holo_map019 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 44 57 55 35 2 9 24 28 (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165)
    IntegerQuarticData.mixed2 ordered_query2054 ordered_query3874 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 57 44 55 48 2 1 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query2067 ordered_query3003 First066Data.first066_mixed_map048
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 44 57 30 48 2 22 10 28 1 1 (-8754044484232528676503037730)
    (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query3729 ordered_query3849 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 55 57 44 30 35 2 21 18 28 1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query3742 ordered_query2978
    First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0606 (by decide +kernel) )) scalar030_00)

theorem coefficient_1600_2046 :
    rowColumnCheck integerGrams directData pair1600 2046 = true :=
  row_decoded_column integerGrams directData pair1600 pair2046 2046 pair_query2046.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1600 pair2046 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1600 pair2046 30 55 45 66 0 0 0 0 0 pair_query1600.permutations pair_query2046.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1600 pair2046 1600 2046 19 2 9 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1600 pair_query2046 holo_map019 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 45 66 55 3 2 9 27 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2055 ordered_query4477 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 66 45 55 16 1 9 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2076 ordered_query3070 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0398 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 45 66 30 16 1 28 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3730 ordered_query4452
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 66 45 30 3 2 22 18 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3751 ordered_query3045 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) )) scalar065_10)

theorem coefficient_1600_2066 :
    rowColumnCheck integerGrams directData pair1600 2066 = true :=
  row_decoded_column integerGrams directData pair1600 pair2066 2066 pair_query2066.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1600 pair2066 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1600 pair2066 30 55 46 65 0 0 0 0 0 pair_query1600.permutations pair_query2066.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1600 pair2066 1600 2066 19 2 9 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1600 pair_query2066 holo_map019 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 46 65 55 1 1 9 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2056 ordered_query4410 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0398 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 65 46 55 18 2 9 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2075 ordered_query3137 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 46 65 30 18 2 22 18 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3731 ordered_query4385
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 65 46 30 1 1 28 19 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3750 ordered_query3112 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1139 (by decide +kernel) )) scalar065_10)

theorem coefficient_1601_0047 :
    rowColumnCheck integerGrams directData pair1601 47 = true :=
  row_decoded_column integerGrams directData pair1601 pair0047 47 pair_query0047.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair0047 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1601 pair0047 30 56 0 47 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query1601.permutations
    pair_query0047.permutations (row_hnum_of_cached_queries integerGrams directData pair1601 pair0047 1601 47 17 1 9 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query1601
    pair_query0047 holo_map017 holo_dim1 holo_nums1 entry_holo1_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 0 47 56 32 1 10 8 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query2010 ordered_query3205 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0408 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 47 0 56 49 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query2057 ordered_query0056 First066Data.first066_mixed_map049
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 0 47 30 49 2 17 10 28 1 1 (-9808475202645393100055769540)
    (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query3752 ordered_query3179 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 56 47 0 30 32 1 18 0 40 1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query3799 ordered_query0030
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0720 (by decide +kernel) )) scalar057_05)

theorem coefficient_1601_0114 :
    rowColumnCheck integerGrams directData pair1601 114 = true :=
  row_decoded_column integerGrams directData pair1601 pair0114 114 pair_query0114.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair0114 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1601
    pair0114 30 56 1 48 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1601.permutations pair_query0114.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1601 pair0114 1601 114 17 1 9 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1601 pair_query0114 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 1 48 56 40 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2011 ordered_query3272 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 48
    1 56 57 3 1 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2058 ordered_query0123 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 1 48 30 57 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query3753 ordered_query3246 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 48
    1 30 40 2 15 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3800 ordered_query0097 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_1601_0180 :
    rowColumnCheck integerGrams directData pair1601 180 = true :=
  row_decoded_column integerGrams directData pair1601 pair0180 180 pair_query0180.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair0180 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1601
    pair0180 30 56 2 49 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1601.permutations pair_query0180.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1601 pair0180 1601 180 17 1 9 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1601 pair_query0180 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 2 49 56 168 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2012 ordered_query3339 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 49
    2 56 185 3 1 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2059 ordered_query0190 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 2 49 30 185 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query3754 ordered_query3313 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 49
    2 30 168 2 15 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3801 ordered_query0164 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_1601_0245 :
    rowColumnCheck integerGrams directData pair1601 245 = true :=
  row_decoded_column integerGrams directData pair1601 pair0245 245 pair_query0245.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair0245 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1601
    pair0245 30 56 3 50 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1601.permutations pair_query0245.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1601 pair0245 1601 245 17 1 9 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1601 pair_query0245 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 3 50 56 160 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2013 ordered_query3406 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 50
    3 56 177 3 1 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2060 ordered_query0257 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 3 50 30 177 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query3755 ordered_query3380 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 50
    3 30 160 2 15 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3802 ordered_query0231 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_1601_0309 :
    rowColumnCheck integerGrams directData pair1601 309 = true :=
  row_decoded_column integerGrams directData pair1601 pair0309 309 pair_query0309.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair0309 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1601
    pair0309 30 56 4 51 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1601.permutations pair_query0309.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1601 pair0309 1601 309 17 1 9 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1601 pair_query0309 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 4 51 56 36 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2014 ordered_query3473 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 51
    4 56 53 3 1 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2061 ordered_query0324 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 4 51 30 53 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query3756 ordered_query3447 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 51
    4 30 36 2 15 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3803 ordered_query0298 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_1601_0552 :
    rowColumnCheck integerGrams directData pair1601 552 = true :=
  row_decoded_column integerGrams directData pair1601 pair0552 552 pair_query0552.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair0552 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1601
    pair0552 30 56 8 52 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1601.permutations pair_query0552.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1601 pair0552 1601 552 17 1 9 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1601 pair_query0552 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 8 52 56 100 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2018 ordered_query3540 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 52
    8 56 117 3 1 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2062 ordered_query0592 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 8 52 30 117 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query3760 ordered_query3514 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 52
    8 30 100 2 15 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3804 ordered_query0566 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_1601_0779 :
    rowColumnCheck integerGrams directData pair1601 779 = true :=
  row_decoded_column integerGrams directData pair1601 pair0779 779 pair_query0779.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair0779 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1601
    pair0779 30 56 12 53 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1601.permutations pair_query0779.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1601 pair0779 1601 779 17 1 9 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1601 pair_query0779 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 12 53 56 96 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2022 ordered_query3607 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 53
    12 56 113 3 1 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2063 ordered_query0860 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 12 53 30 113 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250
    IntegerQuarticData.mixed3 ordered_query3764 ordered_query3581 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 56 53 12 30 96 2 15 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3805 ordered_query0834 First066Data.first066_mixed_map096
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_1601_0990 :
    rowColumnCheck integerGrams directData pair1601 990 = true :=
  row_decoded_column integerGrams directData pair1601 pair0990 990 pair_query0990.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair0990 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1601 pair0990 30 56 16 54 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query1601.permutations
    pair_query0990.permutations (row_hnum_of_cached_queries integerGrams directData pair1601 pair0990 1601 990 17 1 9 7 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query1601
    pair_query0990 holo_map017 holo_dim1 holo_nums1 entry_holo1_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 16 54 56 34 1 30 28 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2026 ordered_query3674 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1228 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 54 16 56 51 2 9 8 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query2064 ordered_query1128
    First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 16 54 30 51 2 19 18 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query3768 ordered_query3648 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0550 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 54 16 30 34 1 38 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
    ordered_query3806 ordered_query1102 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1540 (by decide +kernel) )) scalar057_01)

theorem coefficient_1601_1320 :
    rowColumnCheck integerGrams directData pair1601 1320 = true :=
  row_decoded_column integerGrams directData pair1601 pair1320 1320 pair_query1320.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair1320 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1601 pair1320 30 56 23 55 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query1601.permutations
    pair_query1320.permutations (row_hnum_of_cached_queries integerGrams directData pair1601 pair1320 1601 1320 17 1 9 8 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query1601
    pair_query1320 holo_map017 holo_dim1 holo_nums1 entry_holo1_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 23 55 56 2 1 30 28 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query2033 ordered_query3741 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1228 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 55 23 56 19 2 9 8 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query2065 ordered_query1597 First066Data.first066_mixed_map019
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 23 55 30 19 2 19 18 28 1 1 (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query3775 ordered_query3715 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0550 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 56 55 23 30 2 1 38 20 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3807 ordered_query1571
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1540 (by decide +kernel) )) scalar057_01)

theorem coefficient_1601_1601 :
    rowColumnCheck integerGrams directData pair1601 1601 = true :=
  row_decoded_column integerGrams directData pair1601 pair1601 1601 pair_query1601.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair1601 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1601 pair1601 30 56 30 56 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query1601.permutations
    pair_query1601.permutations (row_hnum_of_cached_queries integerGrams directData pair1601 pair1601 1601 1601 17 1 9 9 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query1601
    pair_query1601 holo_map017 holo_dim1 holo_nums1 entry_holo1_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 30 56 56 0 0 30 56 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query2040 ordered_query3808 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2066 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 56 30 56 17 1 9 9 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query2066 ordered_query2066 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0369 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 30 56 30 17 1 19 19 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query3782 ordered_query3782 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0779 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 56 56 30 30 0 0 56 30 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query3808 ordered_query2040
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3782 (by decide +kernel) )) scalar057_06)

theorem coefficient_1601_1833 :
    rowColumnCheck integerGrams directData pair1601 1833 = true :=
  row_decoded_column integerGrams directData pair1601 pair1833 1833 pair_query1833.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair1833 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1601 pair1833 30 56 37 57 0 0 0 0 0 pair_query1601.permutations pair_query1833.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1601 pair1833 1601 1833 17 1 9 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1601 pair_query1833 holo_map017 holo_dim1 holo_nums1 entry_holo1_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 37 57 56 33 2 1 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2047 ordered_query3875 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 57 37 56 48 2 1 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2067 ordered_query2535 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 37 57 30 48 2 21 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3789 ordered_query3849
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 57 37 30 33 2 21 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3809 ordered_query2509 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) )) scalar065_10)

theorem coefficient_1601_1863 :
    rowColumnCheck integerGrams directData pair1601 1863 = true :=
  row_decoded_column integerGrams directData pair1601 pair1863 1863 pair_query1863.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair1863 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1601 pair1863 30 56 38 58 0 0 0 0 0 pair_query1601.permutations pair_query1863.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1601 pair1863 1601 1863 17 1 9 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1601 pair_query1863 holo_map017 holo_dim1 holo_nums1 entry_holo1_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 38 58 56 41 3 1 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2048 ordered_query3942 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 58 38 56 56 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2068 ordered_query2602 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 38 58 30 56 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3790 ordered_query3916
    First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 58 38 30 41 3 15 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3810 ordered_query2576 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_1601_1892 :
    rowColumnCheck integerGrams directData pair1601 1892 = true :=
  row_decoded_column integerGrams directData pair1601 pair1892 1892 pair_query1892.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair1892 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1601 pair1892 30 56 39 59 0 0 0 0 0 pair_query1601.permutations pair_query1892.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1601 pair1892 1601 1892 17 1 9 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1601 pair_query1892 holo_map017 holo_dim1 holo_nums1 entry_holo1_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 39 59 56 169 3 1 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2049 ordered_query4009 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 30 59 39 56 184 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2069 ordered_query2669 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 39 59 30 184 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3791 ordered_query3983
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 59 39 30 169 3 15 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3811 ordered_query2643 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_1601_1920 :
    rowColumnCheck integerGrams directData pair1601 1920 = true :=
  row_decoded_column integerGrams directData pair1601 pair1920 1920 pair_query1920.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair1920 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1601 pair1920 30 56 40 60 0 0 0 0 0 pair_query1601.permutations pair_query1920.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1601 pair1920 1601 1920 17 1 9 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1601 pair_query1920 holo_map017 holo_dim1 holo_nums1 entry_holo1_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 40 60 56 161 3 1 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2050 ordered_query4076 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 30 60 40 56 176 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2070 ordered_query2736 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 40 60 30 176 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3792 ordered_query4050
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 60 40 30 161 3 15 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3812 ordered_query2710 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_1601_1947 :
    rowColumnCheck integerGrams directData pair1601 1947 = true :=
  row_decoded_column integerGrams directData pair1601 pair1947 1947 pair_query1947.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair1947 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1601 pair1947 30 56 41 61 0 0 0 0 0 pair_query1601.permutations pair_query1947.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1601 pair1947 1601 1947 17 1 9 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1601 pair_query1947 holo_map017 holo_dim1 holo_nums1 entry_holo1_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 41 61 56 37 3 1 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2051 ordered_query4143 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 61 41 56 52 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2071 ordered_query2803 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 41 61 30 52 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3793 ordered_query4117
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 61 41 30 37 3 15 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3813 ordered_query2777 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_1601_1973 :
    rowColumnCheck integerGrams directData pair1601 1973 = true :=
  row_decoded_column integerGrams directData pair1601 pair1973 1973 pair_query1973.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair1973 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1601 pair1973 30 56 42 62 0 0 0 0 0 pair_query1601.permutations pair_query1973.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1601 pair1973 1601 1973 17 1 9 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1601 pair_query1973 holo_map017 holo_dim1 holo_nums1 entry_holo1_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 42 62 56 101 3 1 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2052 ordered_query4210 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 30 62 42 56 116 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2072 ordered_query2870 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 42 62 30 116 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3794 ordered_query4184
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 62 42 30 101 3 15 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3814 ordered_query2844 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_1601_1998 :
    rowColumnCheck integerGrams directData pair1601 1998 = true :=
  row_decoded_column integerGrams directData pair1601 pair1998 1998 pair_query1998.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair1998 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1601 pair1998 30 56 43 63 0 0 0 0 0 pair_query1601.permutations pair_query1998.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1601 pair1998 1601 1998 17 1 9 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1601 pair_query1998 holo_map017 holo_dim1 holo_nums1 entry_holo1_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 43 63 56 97 3 1 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2053 ordered_query4277 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 63 43 56 112 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2073 ordered_query2937 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 43 63 30 112 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3795 ordered_query4251
    First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 63 43 30 97 3 15 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3815 ordered_query2911 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_1601_2022 :
    rowColumnCheck integerGrams directData pair1601 2022 = true :=
  row_decoded_column integerGrams directData pair1601 pair2022 2022 pair_query2022.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair2022 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1601 pair2022 30 56 44 64 0 0 0 0 0 pair_query1601.permutations pair_query2022.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1601 pair2022 1601 2022 17 1 9 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1601 pair_query2022 holo_map017 holo_dim1 holo_nums1 entry_holo1_0197 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 44 64 56 35 2 9 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2054 ordered_query4344 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0278
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 64 44 56 50 2 9 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2074 ordered_query3004 First066Data.first066_mixed_map050
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 44 64 30 50 2 23 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query3796 ordered_query4318 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 64
    44 30 35 2 23 18 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3816 ordered_query2978 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel)
    )) scalar065_10)

theorem coefficient_1601_2045 :
    rowColumnCheck integerGrams directData pair1601 2045 = true :=
  row_decoded_column integerGrams directData pair1601 pair2045 2045 pair_query2045.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair2045 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1601 pair2045 30 56 45 65 0 0 0 0 0 pair_query1601.permutations pair_query2045.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1601 pair2045 1601 2045 17 1 9 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1601 pair_query2045 holo_map017 holo_dim1 holo_nums1 entry_holo1_0198 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 45 65 56 3 2 9 26 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2055 ordered_query4411 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 65 45 56 18 2 9 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2075 ordered_query3071 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 45 65 30 18 2 23 18 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3797 ordered_query4385
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 65 45 30 3 2 23 18 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3817 ordered_query3045 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) )) scalar065_10)

theorem coefficient_1601_2067 :
    rowColumnCheck integerGrams directData pair1601 2067 = true :=
  row_decoded_column integerGrams directData pair1601 pair2067 2067 pair_query2067.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair2067 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1601 pair2067 30 56 46 66 0 0 0 0 0 pair_query1601.permutations pair_query2067.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1601 pair2067 1601 2067 17 1 9 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1601 pair_query2067 holo_map017 holo_dim1 holo_nums1 entry_holo1_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 46 66 56 1 1 9 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2056 ordered_query4478 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0399 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 66 46 56 16 1 9 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2076 ordered_query3138 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0399 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 46 66 30 16 1 29 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3798 ordered_query4452
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 66 46 30 1 1 29 19 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3818 ordered_query3112 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1179 (by decide +kernel) )) scalar065_10)

theorem coefficient_1602_0066 :
    rowColumnCheck integerGrams directData pair1602 66 = true :=
  row_decoded_column integerGrams directData pair1602 pair0066 66 pair_query0066.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1602 pair0066 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1602 pair0066 30 57 0 66 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query1602.permutations
    pair_query0066.permutations (row_hnum_of_cached_queries integerGrams directData pair1602 pair0066 1602 66 48 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query1602
    pair_query0066 holo_map048 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 0 66 57 32 1 10 19 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query2010 ordered_query4479 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0419 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 66 0 57 16 1 9 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query2076 ordered_query0057 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0360 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 0 66 30 16 1 10 19 40 1 1 (-39631453122590399246896669950)
    (-39631453122590399246896669950) IntegerQuarticData.mixed1 ordered_query3819 ordered_query4452 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0419 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 66 0 30 32 1 9 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query3885 ordered_query0030
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0360 (by decide +kernel) )) scalar030_05)

theorem coefficient_1602_1001 :
    rowColumnCheck integerGrams directData pair1602 1001 = true :=
  row_decoded_column integerGrams directData pair1602 pair1001 1001 pair_query1001.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1602 pair1001 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1602 pair1001 30 57 16 65 0 0 0 0 0 pair_query1602.permutations pair_query1001.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1602 pair1001 1602 1001 48 2 1 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1602 pair_query1001 holo_map048 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    16 65 57 34 1 30 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2026 ordered_query4412 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1219 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 30 65 16 57 18 2 9 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2075 ordered_query1129 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 16 65 30 18 2 10 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3835 ordered_query4385
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 65 16 30 34 1 9 20 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query3884 ordered_query1102 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0380 (by decide +kernel) )) scalar065_10)

theorem coefficient_1602_1329 :
    rowColumnCheck integerGrams directData pair1602 1329 = true :=
  row_decoded_column integerGrams directData pair1602 pair1329 1329 pair_query1329.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1602 pair1329 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1602 pair1329 30 57 23 64 0 0 0 0 0 pair_query1602.permutations pair_query1329.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1602 pair1329 1602 1329 48 2 1 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1602 pair_query1329 holo_map048 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    23 64 57 2 1 30 19 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2033 ordered_query4345 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1219 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 64 23 57 50 2 9 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2074 ordered_query1598 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 23 64 30 50 2 10 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3842 ordered_query4318
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 64 23 30 2 1 9 20 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3883 ordered_query1571 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0380 (by decide +kernel) )) scalar065_10)

theorem coefficient_1602_1602 :
    rowColumnCheck integerGrams directData pair1602 1602 = true :=
  row_decoded_column integerGrams directData pair1602 pair1602 1602 pair_query1602.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1602 pair1602 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1602
    pair1602 30 57 30 57 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query1602.permutations pair_query1602.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1602 pair1602 1602 1602 48 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query1602 pair_query1602 holo_map048 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 30 57 57 0 0 30 57 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query2040
    ordered_query3876 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 57 30 57 48 2 1 1 28
    1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query2067 ordered_query2067 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 30 57 30 48 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query3849
    ordered_query3849 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 57 30 30 0 0 57 30 67
    1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query3876 ordered_query2040 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3849 (by decide +kernel) )) scalar030_07)

theorem coefficient_1602_1639 :
    rowColumnCheck integerGrams directData pair1602 1639 = true :=
  row_decoded_column integerGrams directData pair1602 pair1639 1639 pair_query1639.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1602 pair1639 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1602 pair1639 30 57 31 58 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1602.permutations
    pair_query1639.permutations (row_hnum_of_cached_queries integerGrams directData pair1602 pair1639 1602 1639 48 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1602
    pair_query1639 holo_map048 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 31 58 57 8 1 6 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query2041 ordered_query3943 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    58 31 57 56 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2068 ordered_query2134 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 31 58 30 56 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3850 ordered_query3916 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 57 58 31 30 8 1 9 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3877 ordered_query2107 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0376 (by decide +kernel) )) scalar063_03)

theorem coefficient_1602_1675 :
    rowColumnCheck integerGrams directData pair1602 1675 = true :=
  row_decoded_column integerGrams directData pair1602 pair1675 1675 pair_query1675.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1602 pair1675 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1602 pair1675 30 57 32 59 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1602.permutations
    pair_query1675.permutations (row_hnum_of_cached_queries integerGrams directData pair1602 pair1675 1602 1675 48 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1602
    pair_query1675 holo_map048 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 32 59 57 136 1 6 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query2042 ordered_query4010 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    59 32 57 184 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2069 ordered_query2201 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 32 59 30 184 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3851 ordered_query3983 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 57 59 32 30 136 1 9 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3878 ordered_query2174 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0376 (by decide +kernel) )) scalar063_03)

theorem coefficient_1602_1710 :
    rowColumnCheck integerGrams directData pair1602 1710 = true :=
  row_decoded_column integerGrams directData pair1602 pair1710 1710 pair_query1710.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1602 pair1710 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1602 pair1710 30 57 33 60 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1602.permutations
    pair_query1710.permutations (row_hnum_of_cached_queries integerGrams directData pair1602 pair1710 1602 1710 48 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1602
    pair_query1710 holo_map048 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 33 60 57 128 1 6 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query2043 ordered_query4077 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    60 33 57 176 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2070 ordered_query2268 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 33 60 30 176 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3852 ordered_query4050 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 57 60 33 30 128 1 9 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3879 ordered_query2241 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0376 (by decide +kernel) )) scalar063_03)

theorem coefficient_1602_1744 :
    rowColumnCheck integerGrams directData pair1602 1744 = true :=
  row_decoded_column integerGrams directData pair1602 pair1744 1744 pair_query1744.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1602 pair1744 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1602 pair1744 30 57 34 61 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1602.permutations
    pair_query1744.permutations (row_hnum_of_cached_queries integerGrams directData pair1602 pair1744 1602 1744 48 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1602
    pair_query1744 holo_map048 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 34 61 57 4 1 6 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query2044 ordered_query4144 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    61 34 57 52 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2071 ordered_query2335 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 34 61 30 52 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3853 ordered_query4117 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 57 61 34 30 4 1 9 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3880 ordered_query2308 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0376 (by decide +kernel) )) scalar063_03)

theorem coefficient_1602_1777 :
    rowColumnCheck integerGrams directData pair1602 1777 = true :=
  row_decoded_column integerGrams directData pair1602 pair1777 1777 pair_query1777.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1602 pair1777 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1602 pair1777 30 57 35 62 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1602.permutations
    pair_query1777.permutations (row_hnum_of_cached_queries integerGrams directData pair1602 pair1777 1602 1777 48 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1602
    pair_query1777 holo_map048 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 35 62 57 68 1 6 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query2045 ordered_query4211 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    62 35 57 116 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2072 ordered_query2402 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 35 62 30 116 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3854 ordered_query4184 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 57 62 35 30 68 1 9 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3881 ordered_query2375 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0376 (by decide +kernel) )) scalar063_03)

theorem coefficient_1602_1809 :
    rowColumnCheck integerGrams directData pair1602 1809 = true :=
  row_decoded_column integerGrams directData pair1602 pair1809 1809 pair_query1809.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1602 pair1809 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1602 pair1809 30 57 36 63 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1602.permutations
    pair_query1809.permutations (row_hnum_of_cached_queries integerGrams directData pair1602 pair1809 1602 1809 48 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1602
    pair_query1809 holo_map048 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 36 63 57 64 1 6 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query2046 ordered_query4278 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    63 36 57 112 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2073 ordered_query2469 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 36 63 30 112 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3855 ordered_query4251 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 57 63 36 30 64 1 9 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3882 ordered_query2442 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0376 (by decide +kernel) )) scalar063_03)

theorem coefficient_1602_1832 :
    rowColumnCheck integerGrams directData pair1602 1832 = true :=
  row_decoded_column integerGrams directData pair1602 pair1832 1832 pair_query1832.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1602 pair1832 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1602 pair1832 30 57 37 56 0 0 0 0 0 pair_query1602.permutations pair_query1832.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1602 pair1832 1602 1832 48 2 1 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1602 pair_query1832 holo_map048 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 37 56 57 33 2 1 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2047 ordered_query3809 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 56 37 57 17 1 9 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2066 ordered_query2536 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0380 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 37 56 30 17 1 30 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3856 ordered_query3782
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1219 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 56 37 30 33 2 24 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3875 ordered_query2509 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) )) scalar065_10)

theorem coefficient_1602_2013 :
    rowColumnCheck integerGrams directData pair1602 2013 = true :=
  row_decoded_column integerGrams directData pair1602 pair2013 2013 pair_query2013.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1602 pair2013 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1602 pair2013 30 57 44 55 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query1602.permutations
    pair_query2013.permutations (row_hnum_of_cached_queries integerGrams directData pair1602 pair2013 1602 2013 48 2 1 12 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query1602
    pair_query2013 holo_map048 holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 44 55 57 35 2 9 21 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query2054 ordered_query3742 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0273 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 55 44 57 19 2 9 21 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query2065 ordered_query3005 First066Data.first066_mixed_map019
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 44 55 30 19 2 24 18 28 (-1) 1 36054716399599463140659507423
    (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query3863 ordered_query3715 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 55 44 30 35 2 24 18 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query3874 ordered_query2978
    First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690 (by decide +kernel) )) scalar056_12)

theorem coefficient_1602_2034 :
    rowColumnCheck integerGrams directData pair1602 2034 = true :=
  row_decoded_column integerGrams directData pair1602 pair2034 2034 pair_query2034.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1602 pair2034 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1602
    pair2034 30 57 45 54 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query1602.permutations pair_query2034.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1602 pair2034 1602 2034 48 2 1 13 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query1602 pair_query2034 holo_map048
    holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 45 54 57 3 2 9 21 28 1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query2055 ordered_query3675 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 54
    45 57 51 2 9 21 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2064 ordered_query3072 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 45 54 30 51 2 24 18 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423
    IntegerQuarticData.mixed2 ordered_query3864 ordered_query3648 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 57 54 45 30 3 2 24 18 28 1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query3873 ordered_query3045 First066Data.first066_mixed_map003
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690 (by decide +kernel) )) scalar056_00)

theorem coefficient_1602_2048 :
    rowColumnCheck integerGrams directData pair1602 2048 = true :=
  row_decoded_column integerGrams directData pair1602 pair2048 2048 pair_query2048.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1602 pair2048 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1602 pair2048 30 57 46 47 0 0 0 0 0 pair_query1602.permutations pair_query2048.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1602 pair2048 1602 2048 48 2 1 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1602 pair_query2048 holo_map048 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 46 47 57 1 1 9 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2056 ordered_query3206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0380 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 47 46 57 49 2 1 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2057 ordered_query3139 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 46 47 30 49 2 24 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3865 ordered_query3179
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 47 46 30 1 1 30 19 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3866 ordered_query3112 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1219 (by decide +kernel) )) scalar065_10)

theorem coefficient_1603_0132 :
    rowColumnCheck integerGrams directData pair1603 132 = true :=
  row_decoded_column integerGrams directData pair1603 pair0132 132 pair_query0132.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1603 pair0132 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1603
    pair0132 30 58 1 66 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query1603.permutations pair_query0132.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1603 pair0132 1603 132 56 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1603 pair_query0132 holo_map056
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 1 66 58 40 2 10 16 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query2011 ordered_query4480 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 66
    1 58 16 1 9 1 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2076 ordered_query0125 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0361 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 1 66 30 16 1 11 19 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950)
    IntegerQuarticData.mixed1 ordered_query3887 ordered_query4452 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0459 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 66 1 30 40 2 7 1 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3952 ordered_query0097 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0197 (by decide +kernel) )) scalar030_04)

theorem coefficient_1603_1051 :
    rowColumnCheck integerGrams directData pair1603 1051 = true :=
  row_decoded_column integerGrams directData pair1603 pair1051 1051 pair_query1051.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1603 pair1051 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1603 pair1051 30 58 17 65 0 0 0 0 0 pair_query1603.permutations pair_query1051.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1603 pair1051 1603 1051 56 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1603 pair_query1051 holo_map056 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    17 65 58 42 2 24 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2027 ordered_query4413 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0688 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 65 17 58 18 2 9 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2075 ordered_query1197 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 17 65 30 18 2 11 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3903 ordered_query4385
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 65 17 30 42 2 7 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3951 ordered_query1169 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_1603_1372 :
    rowColumnCheck integerGrams directData pair1603 1372 = true :=
  row_decoded_column integerGrams directData pair1603 pair1372 1372 pair_query1372.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1603 pair1372 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1603 pair1372 30 58 24 64 0 0 0 0 0 pair_query1603.permutations pair_query1372.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1603 pair1372 1603 1372 56 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1603 pair_query1372 holo_map056 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    24 64 58 10 2 24 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2034 ordered_query4346 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0688 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 64 24 58 50 2 9 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2074 ordered_query1666 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 24 64 30 50 2 11 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3910 ordered_query4318
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 64 24 30 10 2 7 21 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3950 ordered_query1638 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_1603_1603 :
    rowColumnCheck integerGrams directData pair1603 1603 = true :=
  row_decoded_column integerGrams directData pair1603 pair1603 1603 pair_query1603.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1603 pair1603 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1603 pair1603 30 58 30 58 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query1603.permutations
    pair_query1603.permutations (row_hnum_of_cached_queries integerGrams directData pair1603 pair1603 1603 1603 56 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query1603
    pair_query1603 holo_map056 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 30 58 58 0 0 30 58 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query2040 ordered_query3944 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2068 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 58 30 58 56 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query2068 ordered_query2068 First066Data.first066_mixed_map056
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 30 58 30 56 3 8 8 18 1 1 64675141289472036797976301800
    64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query3916 ordered_query3916 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 58 30 30 0 0 58 30 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3944 ordered_query2040
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3916 (by decide +kernel) )) scalar030_06)

theorem coefficient_1603_1638 :
    rowColumnCheck integerGrams directData pair1603 1638 = true :=
  row_decoded_column integerGrams directData pair1603 pair1638 1638 pair_query1638.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1603 pair1638 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1603
    pair1638 30 58 31 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query1603.permutations pair_query1638.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1603 pair1638 1603 1638 56 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1603 pair_query1638 holo_map056
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 31 57 58 8 1 6 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query2041 ordered_query3877 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 57 31 58 48 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2067 ordered_query2135 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 31 57 30 48 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3917
    ordered_query3849 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 57 31 30 8 1 19 16 40
    1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3943 ordered_query2107 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0776
    (by decide +kernel) )) scalar030_03)

theorem coefficient_1603_1676 :
    rowColumnCheck integerGrams directData pair1603 1676 = true :=
  row_decoded_column integerGrams directData pair1603 pair1676 1676 pair_query1676.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1603 pair1676 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1603 pair1676 30 58 32 60 0 0 0 0 0 pair_query1603.permutations pair_query1676.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1603 pair1676 1603 1676 56 3 1 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1603 pair_query1676 holo_map056 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 32
    60 58 136 1 6 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2042 ordered_query4078 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 60 32 58 176 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2070 ordered_query2202 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 32 60 30 176 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3918 ordered_query4050
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 60 32 30 136 1 29 16 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3946 ordered_query2174 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1176 (by decide +kernel) )) scalar065_10)

theorem coefficient_1603_1709 :
    rowColumnCheck integerGrams directData pair1603 1709 = true :=
  row_decoded_column integerGrams directData pair1603 pair1709 1709 pair_query1709.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1603 pair1709 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1603 pair1709 30 58 33 59 0 0 0 0 0 pair_query1603.permutations pair_query1709.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1603 pair1709 1603 1709 56 3 1 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1603 pair_query1709 holo_map056 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 33
    59 58 128 1 6 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2043 ordered_query4011 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0269 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 59 33 58 184 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2069 ordered_query2269 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 33 59 30 184 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3919 ordered_query3983
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 59 33 30 128 1 39 16 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3945 ordered_query2241 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1576 (by decide +kernel) )) scalar065_10)

theorem coefficient_1603_1861 :
    rowColumnCheck integerGrams directData pair1603 1861 = true :=
  row_decoded_column integerGrams directData pair1603 pair1861 1861 pair_query1861.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1603 pair1861 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1603 pair1861 30 58 38 56 0 0 0 0 0 pair_query1603.permutations pair_query1861.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1603 pair1861 1603 1861 56 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1603 pair_query1861 holo_map056 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    38 56 58 41 3 1 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2048 ordered_query3810 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0033 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 56 38 58 17 1 9 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2066 ordered_query2604 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0381 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 38 56 30 17 1 31 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3924 ordered_query3782
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 56 38 30 41 3 16 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3942 ordered_query2576 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) )) scalar065_10)

theorem coefficient_1603_2049 :
    rowColumnCheck integerGrams directData pair1603 2049 = true :=
  row_decoded_column integerGrams directData pair1603 pair2049 2049 pair_query2049.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1603 pair2049 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1603 pair2049 30 58 46 48 0 0 0 0 0 pair_query1603.permutations pair_query2049.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1603 pair2049 1603 2049 56 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1603 pair_query2049 holo_map056 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    46 48 58 1 1 9 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2056 ordered_query3274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0381 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 48 46 58 57 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2058 ordered_query3140 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 46 48 30 57 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3932 ordered_query3246
    First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 48 46 30 1 1 31 19 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3934 ordered_query3112 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1259 (by decide +kernel) )) scalar065_10)

theorem coefficient_1604_0197 :
    rowColumnCheck integerGrams directData pair1604 197 = true :=
  row_decoded_column integerGrams directData pair1604 pair0197 197 pair_query0197.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1604 pair0197 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1604
    pair0197 30 59 2 66 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query1604.permutations pair_query0197.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1604 pair0197 1604 197 184 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1604 pair_query0197 holo_map184
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 2 66 59 168 2 10 16 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query2012 ordered_query4481 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 66
    2 59 16 1 9 2 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2076 ordered_query0193 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0362 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 2 66 30 16 1 12 19 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950)
    IntegerQuarticData.mixed1 ordered_query3955 ordered_query4452 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0499 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 59 66 2 30 168 2 7 1 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4019 ordered_query0164 First066Data.first066_mixed_map168
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0197 (by decide +kernel) )) scalar030_04)

theorem coefficient_1604_1100 :
    rowColumnCheck integerGrams directData pair1604 1100 = true :=
  row_decoded_column integerGrams directData pair1604 pair1100 1100 pair_query1100.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1604 pair1100 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1604 pair1100 30 59 18 65 0 0 0 0 0 pair_query1604.permutations pair_query1100.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1604 pair1100 1604 1100 184 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1604 pair_query1100 holo_map184 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    18 65 59 170 2 24 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2028 ordered_query4414 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0688 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 65 18 59 18 2 9 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2075 ordered_query1265 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 18 65 30 18 2 12 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3971 ordered_query4385
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 65 18 30 170 2 7 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4018 ordered_query1236 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_1604_1414 :
    rowColumnCheck integerGrams directData pair1604 1414 = true :=
  row_decoded_column integerGrams directData pair1604 pair1414 1414 pair_query1414.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1604 pair1414 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1604 pair1414 30 59 25 64 0 0 0 0 0 pair_query1604.permutations pair_query1414.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1604 pair1414 1604 1414 184 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1604 pair_query1414 holo_map184 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    25 64 59 138 2 24 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2035 ordered_query4347 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0688 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 64 25 59 50 2 9 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2074 ordered_query1734 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 25 64 30 50 2 12 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3978 ordered_query4318
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 64 25 30 138 2 7 21 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4017 ordered_query1705 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_1604_1604 :
    rowColumnCheck integerGrams directData pair1604 1604 = true :=
  row_decoded_column integerGrams directData pair1604 pair1604 1604 pair_query1604.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1604 pair1604 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1604 pair1604 30 59 30 59 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query1604.permutations
    pair_query1604.permutations (row_hnum_of_cached_queries integerGrams directData pair1604 pair1604 1604 1604 184 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query1604
    pair_query1604 holo_map184 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 30 59 59 0 0 30 59 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query2040 ordered_query4012 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2069 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 59 30 59 184 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query2069 ordered_query2069 First066Data.first066_mixed_map184
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 30 59 30 184 3 8 8 18 1 1 64675141289472036797976301800
    64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query3983 ordered_query3983 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 59 59 30 30 0 0 59 30 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4012 ordered_query2040
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3983 (by decide +kernel) )) scalar030_06)

theorem coefficient_1604_1641 :
    rowColumnCheck integerGrams directData pair1604 1641 = true :=
  row_decoded_column integerGrams directData pair1604 pair1641 1641 pair_query1641.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1604 pair1641 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1604 pair1641 30 59 31 60 0 0 0 0 0 pair_query1604.permutations pair_query1641.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1604 pair1641 1604 1641 184 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1604 pair_query1641 holo_map184 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    31 60 59 8 1 6 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2041 ordered_query4079 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 60 31 59 176 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2070 ordered_query2136 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 31 60 30 176 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3984 ordered_query4050
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 60 31 30 8 1 29 16 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4013 ordered_query2107 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1176 (by decide +kernel) )) scalar065_10)

theorem coefficient_1604_1673 :
    rowColumnCheck integerGrams directData pair1604 1673 = true :=
  row_decoded_column integerGrams directData pair1604 pair1673 1673 pair_query1673.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1604 pair1673 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1604
    pair1673 30 59 32 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query1604.permutations pair_query1673.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1604 pair1673 1604 1673 184 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1604 pair_query1673 holo_map184
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 32 57 59 136 1 6 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query2042 ordered_query3878 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 57 32 59 48 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2067 ordered_query2203 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 32 57 30 48 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3985
    ordered_query3849 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 57 32 30 136 1 19 16
    40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4010 ordered_query2174 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0776
    (by decide +kernel) )) scalar030_03)

theorem coefficient_1604_1708 :
    rowColumnCheck integerGrams directData pair1604 1708 = true :=
  row_decoded_column integerGrams directData pair1604 pair1708 1708 pair_query1708.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1604 pair1708 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1604 pair1708 30 59 33 58 0 0 0 0 0 pair_query1604.permutations pair_query1708.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1604 pair1708 1604 1708 184 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1604 pair_query1708 holo_map184 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    33 58 59 128 1 6 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2043 ordered_query3945 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 58 33 59 56 3 1 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2068 ordered_query2270 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 33 58 30 56 3 9 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3986 ordered_query3916
    First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 58 33 30 128 1 29 16 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4011 ordered_query2241 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1176 (by decide +kernel) )) scalar065_10)

theorem coefficient_1604_1889 :
    rowColumnCheck integerGrams directData pair1604 1889 = true :=
  row_decoded_column integerGrams directData pair1604 pair1889 1889 pair_query1889.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1604 pair1889 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1604 pair1889 30 59 39 56 0 0 0 0 0 pair_query1604.permutations pair_query1889.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1604 pair1889 1604 1889 184 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1604 pair_query1889 holo_map184 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    39 56 59 169 3 1 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2049 ordered_query3811 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0033 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 56 39 59 17 1 9 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2066 ordered_query2672 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 39 56 30 17 1 32 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3992 ordered_query3782
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 56 39 30 169 3 16 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4009 ordered_query2643 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) )) scalar065_10)

theorem coefficient_1604_2050 :
    rowColumnCheck integerGrams directData pair1604 2050 = true :=
  row_decoded_column integerGrams directData pair1604 pair2050 2050 pair_query2050.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1604 pair2050 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1604 pair2050 30 59 46 49 0 0 0 0 0 pair_query1604.permutations pair_query2050.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1604 pair2050 1604 2050 184 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1604 pair_query2050 holo_map184 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    46 49 59 1 1 9 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2056 ordered_query3342 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0382 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 49 46 59 185 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2059 ordered_query3141 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 46 49 30 185 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3999 ordered_query3313
    First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 49 46 30 1 1 32 19 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4002 ordered_query3112 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1299 (by decide +kernel) )) scalar065_10)

theorem coefficient_1605_0261 :
    rowColumnCheck integerGrams directData pair1605 261 = true :=
  row_decoded_column integerGrams directData pair1605 pair0261 261 pair_query0261.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1605 pair0261 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1605
    pair0261 30 60 3 66 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query1605.permutations pair_query0261.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1605 pair0261 1605 261 176 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1605 pair_query0261 holo_map176
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 3 66 60 160 2 10 16 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query2013 ordered_query4482 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 66
    3 60 16 1 9 3 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2076 ordered_query0261 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0363 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 3 66 30 16 1 13 19 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950)
    IntegerQuarticData.mixed1 ordered_query4023 ordered_query4452 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0539 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 60 66 3 30 160 2 7 1 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4086 ordered_query0231 First066Data.first066_mixed_map160
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0197 (by decide +kernel) )) scalar030_04)

theorem coefficient_1605_1148 :
    rowColumnCheck integerGrams directData pair1605 1148 = true :=
  row_decoded_column integerGrams directData pair1605 pair1148 1148 pair_query1148.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1605 pair1148 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1605 pair1148 30 60 19 65 0 0 0 0 0 pair_query1605.permutations pair_query1148.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1605 pair1148 1605 1148 176 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1605 pair_query1148 holo_map176 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    19 65 60 162 2 24 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2029 ordered_query4415 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0688 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 65 19 60 18 2 9 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2075 ordered_query1333 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 19 65 30 18 2 13 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4039 ordered_query4385
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 65 19 30 162 2 7 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4085 ordered_query1303 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0217 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
