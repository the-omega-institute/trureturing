/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First028/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First028/ColumnBatches/Batch001.coefficient_1500_0575
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1500_0575 :
    rowColumnCheck integerGrams directData pair1500 575 = true :=
  row_decoded_column integerGrams directData pair1500 pair0575 575 pair_query0575.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1500 pair0575 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1500 pair0575 28 30 9 17 0 0 0 0 0 pair_query1500.permutations pair_query0575.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1500 pair0575 1500 575 70 2 11 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1500 pair_query0575 holo_map070 holo_dim2 holo_nums2 entry_holo2_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 9
    17 30 42 2 12 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1885 ordered_query1169 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0357 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 17 9 30 108 3 15 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1893 ordered_query0633 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 9 17 28 108 3 7 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2019 ordered_query1167 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 17 9 28 42 2 24 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2027 ordered_query0631 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0675 (by decide +kernel) )) scalar065_10)

theorem coefficient_1500_0633 :
    rowColumnCheck integerGrams directData pair1500 633 = true :=
  row_decoded_column integerGrams directData pair1500 pair0633 633 pair_query0633.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1500 pair0633 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1500 pair0633 28 30 10 18 0 0 0 0 0 pair_query1500.permutations pair_query0633.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1500 pair0633 1500 633 70 2 11 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1500 pair_query0633 holo_map070 holo_dim2 holo_nums2 entry_holo2_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 10
    18 30 170 2 12 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1886 ordered_query1236 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0357 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 18 10 30 236 3 15 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1894 ordered_query0700 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 10 18 28 236 3 7 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2020 ordered_query1234 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 18 10 28 170 2 24 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2028 ordered_query0698
    mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0675 (by decide +kernel) )) scalar065_10)

theorem coefficient_1500_0690 :
    rowColumnCheck integerGrams directData pair1500 690 = true :=
  row_decoded_column integerGrams directData pair1500 pair0690 690 pair_query0690.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1500 pair0690 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1500 pair0690 28 30 11 19 0 0 0 0 0 pair_query1500.permutations pair_query0690.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1500 pair0690 1500 690 70 2 11 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1500 pair_query0690 holo_map070 holo_dim2 holo_nums2 entry_holo2_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 11
    19 30 162 2 12 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1887 ordered_query1303 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0357 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 19 11 30 228 3 15 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1895 ordered_query0767 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 11 19 28 228 3 7 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2021 ordered_query1301 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 19 11 28 162 2 24 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2029 ordered_query0765
    mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0675 (by decide +kernel) )) scalar065_10)

theorem coefficient_1500_0746 :
    rowColumnCheck integerGrams directData pair1500 746 = true :=
  row_decoded_column integerGrams directData pair1500 pair0746 746 pair_query0746.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1500 pair0746 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1500 pair0746 28 30 12 20 181455657647865285794310501300 (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165) pair_query1500.permutations
    pair_query0746.permutations (row_hnum_of_cached_queries integerGrams directData pair1500 pair0746 1500 746 70 2 11 9 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query1500
    pair_query0746 holo_map070 holo_dim2 holo_nums2 entry_holo2_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 12 20 30 38 2 18 21 28 1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query1888 ordered_query1370 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0525 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    20 12 30 96 2 22 1 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query1896 ordered_query0834 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0617 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 12 20 28 96 2 10 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query2022 ordered_query1368 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0307 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 20 12 28 38 2 24 9 28 (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query2030 ordered_query0832 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0681 (by decide +kernel) )) scalar056_03)

theorem coefficient_1500_1300 :
    rowColumnCheck integerGrams directData pair1500 1300 = true :=
  row_decoded_column integerGrams directData pair1500 pair1300 1300 pair_query1300.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1500 pair1300 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1500 pair1300 28 30 23 35 (-184442809528552495319483134050) 56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365 pair_query1500.permutations
    pair_query1300.permutations (row_hnum_of_cached_queries integerGrams directData pair1500 pair1300 1500 1300 70 2 11 10 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query1500 pair_query1300 holo_map070 holo_dim2 holo_nums2 entry_holo2_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 23 35 30 68 1 15 16 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query1899 ordered_query2375 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0616 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 35 23 30 2 1 25 20 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1911 ordered_query1571
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 23 35 28 2 1 30 35 40 1 1
    (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2033 ordered_query2373 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 35 23 28 68 1 6 5 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query2045
    ordered_query1569 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0245 (by decide +kernel) )) scalar056_09)

theorem coefficient_1500_1467 :
    rowColumnCheck integerGrams directData pair1500 1467 = true :=
  row_decoded_column integerGrams directData pair1500 pair1467 1467 pair_query1467.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1500 pair1467 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1500 pair1467 28 30 27 36 0 0 0 0 0 pair_query1500.permutations pair_query1467.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1500 pair1467 1500 1467 70 2 11 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1500 pair_query1467 holo_map070 holo_dim2 holo_nums2 entry_holo2_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    28 27 36 30 64 1 25 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1903 ordered_query2442 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 36 27 30 6 2 22 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1912 ordered_query1839 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0637 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 27 36 28 6 2 24 27 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2037 ordered_query2440 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0699 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 36 27 28 64 1 6 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2046 ordered_query1837 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0275 (by decide +kernel) )) scalar065_10)

theorem coefficient_1500_1500 :
    rowColumnCheck integerGrams directData pair1500 1500 = true :=
  row_decoded_column integerGrams directData pair1500 pair1500 1500 pair_query1500.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1500 pair1500 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1500 pair1500 28 30 28 30 189990869593946265238772052675 (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980) pair_query1500.permutations
    pair_query1500.permutations (row_hnum_of_cached_queries integerGrams directData pair1500 pair1500 1500 1500 70 2 11 11 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query1500
    pair_query1500 holo_map070 holo_dim2 holo_nums2 entry_holo2_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 30 30 0 0 28 30 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query1904 ordered_query2040 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1906 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 28 30 28 30 70 2 21 21 28 1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query1906 ordered_query1906 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0609 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 28 30 28 70 2 24 24 28 1 1 63739462047788371925818057320 63739462047788371925818057320
    IntegerQuarticData.mixed2 ordered_query2038 ordered_query2038 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0696 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    30 28 28 0 0 30 28 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2040 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2038 (by decide +kernel) )) scalar056_14)

theorem coefficient_1500_1542 :
    rowColumnCheck integerGrams directData pair1500 1542 = true :=
  row_decoded_column integerGrams directData pair1500 pair1542 1542 pair_query1542.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1500 pair1542 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1500 pair1542 28 30 29 34 0 0 0 0 0 pair_query1500.permutations pair_query1542.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1500 pair1542 1500 1542 70 2 11 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1500 pair_query1542 holo_map070 holo_dim2 holo_nums2 entry_holo2_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    28 29 34 30 4 1 25 16 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1905 ordered_query2308 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 34 29 30 66 2 22 21 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1910 ordered_query1973 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0637 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 29 34 28 66 2 24 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2039 ordered_query2306 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0699 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 34 29 28 4 1 6 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2044 ordered_query1971 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0275 (by decide +kernel) )) scalar065_10)

theorem coefficient_1500_1955 :
    rowColumnCheck integerGrams directData pair1500 1955 = true :=
  row_decoded_column integerGrams directData pair1500 pair1955 1955 pair_query1955.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1500 pair1955 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1500 pair1955 28 30 42 44 0 0 0 0 0 pair_query1500.permutations pair_query1955.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1500 pair1955 1500 1955 70 2 11 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1500 pair_query1955 holo_map070 holo_dim2 holo_nums2 entry_holo2_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    42 44 30 35 2 6 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1918 ordered_query2978 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 44 42 30 101 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1920 ordered_query2844 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 42 44 28 101 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2052 ordered_query2976
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 44 42 28 35 2 9 15 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2054 ordered_query2842 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )) scalar065_10)

theorem coefficient_1500_2160 :
    rowColumnCheck integerGrams directData pair1500 2160 = true :=
  row_decoded_column integerGrams directData pair1500 pair2160 2160 pair_query2160.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1500 pair2160 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1500 pair2160 28 30 52 54 0 0 0 0 0 pair_query1500.permutations pair_query2160.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1500 pair2160 1500 2160 70 2 11 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1500 pair_query2160 holo_map070 holo_dim2 holo_nums2 entry_holo2_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    52 54 30 51 2 6 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1928 ordered_query3648 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 54 52 30 117 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1930 ordered_query3514 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 52 54 28 117 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2062 ordered_query3646
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 54 52 28 51 2 9 15 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2064 ordered_query3512 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )) scalar065_10)

theorem coefficient_1500_2265 :
    rowColumnCheck integerGrams directData pair1500 2265 = true :=
  row_decoded_column integerGrams directData pair1500 pair2265 2265 pair_query2265.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1500 pair2265 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1500 pair2265 28 30 62 64 0 0 0 0 0 pair_query1500.permutations pair_query2265.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1500 pair2265 1500 2265 70 2 11 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1500 pair_query2265 holo_map070 holo_dim2 holo_nums2 entry_holo2_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    62 64 30 50 2 6 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1938 ordered_query4318 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 64 62 30 116 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1940 ordered_query4184 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 62 64 28 116 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2072 ordered_query4316
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 64 62 28 50 2 9 15 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2074 ordered_query4182 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )) scalar065_10)

theorem coefficient_1501_0087 :
    rowColumnCheck integerGrams directData pair1501 87 = true :=
  row_decoded_column integerGrams directData pair1501 pair0087 87 pair_query0087.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1501 pair0087 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1501 pair0087 28 31 1 21 0 0 0 0 0 pair_query1501.permutations pair_query0087.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1501 pair0087 1501 87 78 3 8 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1501 pair_query0087 holo_map078 holo_dim3 holo_nums3 entry_holo3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 1 21
    31 110 3 11 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1877 ordered_query1438 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0213 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 21 1 31 32 1 25 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1897 ordered_query0098 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 1 21 28 32 1 11 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2078 ordered_query1435
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0475 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 21 1 28 110 3 16 0 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2098 ordered_query0095 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0288 (by decide +kernel) )) scalar065_10)

theorem coefficient_1501_0342 :
    rowColumnCheck integerGrams directData pair1501 342 = true :=
  row_decoded_column integerGrams directData pair1501 pair0342 342 pair_query0342.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1501 pair0342 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1501
    pair0342 28 31 5 22 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1501.permutations pair_query0342.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1501 pair0342 1501 342 78 3 8 5 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1501 pair_query0342 holo_map078
    holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 5 22 31 106 3 12 15 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query1881 ordered_query1505 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 22 5 31 36 2 22 2 28 (-1)
    1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1898 ordered_query0366 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0618 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 5 22 28 36 2 11 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2082
    ordered_query1502 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0335 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 22 5 28 106 3 16 6 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2099 ordered_query0363 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0294
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1501_0517 :
    rowColumnCheck integerGrams directData pair1501 517 = true :=
  row_decoded_column integerGrams directData pair1501 pair0517 517 pair_query0517.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1501 pair0517 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1501 pair0517 28 31 8 17 0 0 0 0 0 pair_query1501.permutations pair_query0517.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1501 pair0517 1501 517 78 3 8 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1501 pair_query0517 holo_map078 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 8 17
    31 34 1 15 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1884 ordered_query1170 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0621 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 17 8 31 108 3 15 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1893 ordered_query0567 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 8 17 28 108 3 8 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2085 ordered_query1167 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 17 8 28 34 1 31 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2094 ordered_query0564
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1245 (by decide +kernel) )) scalar065_10)

theorem coefficient_1501_0574 :
    rowColumnCheck integerGrams directData pair1501 574 = true :=
  row_decoded_column integerGrams directData pair1501 pair0574 574 pair_query0574.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1501 pair0574 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1501 pair0574 28 31 9 16 0 0 0 0 0 pair_query1501.permutations pair_query0574.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1501 pair0574 1501 574 78 3 8 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1501 pair_query0574 holo_map078 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 9 16
    31 42 2 12 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1885 ordered_query1103 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0356 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 16 9 31 100 2 21 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1892 ordered_query0634 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0590 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 9 16 28 100 2 11 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2086 ordered_query1100
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0332 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 16 9 28 42 2 25 3 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2093 ordered_query0631 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0703 (by decide +kernel) )) scalar065_10)

theorem coefficient_1501_0634 :
    rowColumnCheck integerGrams directData pair1501 634 = true :=
  row_decoded_column integerGrams directData pair1501 pair0634 634 pair_query0634.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1501 pair0634 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1501
    pair0634 28 31 10 19 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1501.permutations pair_query0634.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1501 pair0634 1501 634 78 3 8 3 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1501 pair_query0634 holo_map078
    holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 10 19 31 170 2 12 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1886 ordered_query1304 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0359 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 19 10 31 228 3 15 3 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1895 ordered_query0701 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0273
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 10 19 28 228 3 10 16 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2087 ordered_query1301
    mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 19 10 28 170 2 26 3 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2096 ordered_query0698 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0731 (by decide +kernel) )) scalar056_06)

theorem coefficient_1501_0689 :
    rowColumnCheck integerGrams directData pair1501 689 = true :=
  row_decoded_column integerGrams directData pair1501 pair0689 689 pair_query0689.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1501 pair0689 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1501 pair0689 28 31 11 18 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1501.permutations
    pair_query0689.permutations (row_hnum_of_cached_queries integerGrams directData pair1501 pair0689 1501 689 78 3 8 4 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1501
    pair_query0689 holo_map078 holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 11 18 31 162 2 12 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1887 ordered_query1237 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0358 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    18 11 31 236 3 15 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1894 ordered_query0768 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 11 18 28 236 3 9 16 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2088 ordered_query1234 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    18 11 28 162 2 27 3 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2095 ordered_query0765 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0759 (by decide +kernel) )) scalar056_02)

theorem coefficient_1501_0800 :
    rowColumnCheck integerGrams directData pair1501 800 = true :=
  row_decoded_column integerGrams directData pair1501 pair0800 800 pair_query0800.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1501 pair0800 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1501 pair0800 28 31 13 20 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1501.permutations
    pair_query0800.permutations (row_hnum_of_cached_queries integerGrams directData pair1501 pair0800 1501 800 78 3 8 6 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1501
    pair_query0800 holo_map078 holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 13 20 31 46 3 12 15 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1889 ordered_query1371 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    20 13 31 96 2 22 2 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1896 ordered_query0902 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0618 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 13 20 28 96 2 11 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2090 ordered_query1368 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0335 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 20 13 28 46 3 16 6 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2097 ordered_query0899 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0294 (by decide +kernel) )) scalar056_01)

theorem coefficient_1501_1343 :
    rowColumnCheck integerGrams directData pair1501 1343 = true :=
  row_decoded_column integerGrams directData pair1501 pair1343 1343 pair_query1343.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1501 pair1343 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1501
    pair1343 28 31 24 35 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1501.permutations pair_query1343.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1501 pair1343 1501 1343 78 3 8 7 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1501 pair_query1343 holo_map078
    holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 24 35 31 76 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query1900 ordered_query2376 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 35 24 31 2 1 25 21 40 1 1
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1911 ordered_query1639 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 24 35 28 2 1 31 35 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2101
    ordered_query2373 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 35 24 28 76 2 4 3 28
    1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2112 ordered_query1636 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0115
    (by decide +kernel) )) scalar056_07)

theorem coefficient_1501_1501 :
    rowColumnCheck integerGrams directData pair1501 1501 = true :=
  row_decoded_column integerGrams directData pair1501 pair1501 1501 pair_query1501.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1501 pair1501 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1501
    pair1501 28 31 28 31 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1501.permutations pair_query1501.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1501 pair1501 1501 1501 78 3 8 8 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1501 pair_query1501 holo_map078
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 31 31 0 0 28 31 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1904 ordered_query2108 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1907 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 31
    28 31 78 3 15 15 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1907 ordered_query1907 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 28 31 28 78 3 16 16 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2105
    ordered_query2105 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 28 28 0 0 31 28 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2108 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2105 (by decide +kernel) )) scalar056_13)

theorem coefficient_1502_0152 :
    rowColumnCheck integerGrams directData pair1502 152 = true :=
  row_decoded_column integerGrams directData pair1502 pair0152 152 pair_query0152.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1502 pair0152 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1502 pair0152 28 32 2 21 0 0 0 0 0 pair_query1502.permutations pair_query0152.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1502 pair0152 1502 152 206 3 8 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1502 pair_query0152 holo_map206 holo_dim3 holo_nums3 entry_holo3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 2
    21 32 238 3 11 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1878 ordered_query1439 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0213 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 21 2 32 32 1 25 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1897 ordered_query0166 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 2 21 28 32 1 12 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2146 ordered_query1435
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 21 2 28 238 3 16 0 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2165 ordered_query0162 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0288 (by decide +kernel) )) scalar065_10)

theorem coefficient_1502_0403 :
    rowColumnCheck integerGrams directData pair1502 403 = true :=
  row_decoded_column integerGrams directData pair1502 pair0403 403 pair_query0403.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1502 pair0403 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1502
    pair0403 28 32 6 22 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1502.permutations pair_query0403.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1502 pair0403 1502 403 206 3 8 5 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1502 pair_query0403 holo_map206
    holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 6 22 32 234 3 12 15 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query1882 ordered_query1506 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 22 6 32 36 2 22 3 28 (-1)
    1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1898 ordered_query0434 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0619 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 6 22 28 36 2 12 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2150
    ordered_query1502 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0363 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 22 6 28 234 3 16 6 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2166 ordered_query0430 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0294
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1502_0518 :
    rowColumnCheck integerGrams directData pair1502 518 = true :=
  row_decoded_column integerGrams directData pair1502 pair0518 518 pair_query0518.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1502 pair0518 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1502 pair0518 28 32 8 18 0 0 0 0 0 pair_query1502.permutations pair_query0518.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1502 pair0518 1502 518 206 3 8 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1502 pair_query0518 holo_map206 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 8
    18 32 34 1 15 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1884 ordered_query1238 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0622 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 18 8 32 236 3 15 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1894 ordered_query0568 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 8 18 28 236 3 8 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2152 ordered_query1234 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 18 8 28 34 1 32 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2162 ordered_query0564
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1285 (by decide +kernel) )) scalar065_10)

theorem coefficient_1502_0577 :
    rowColumnCheck integerGrams directData pair1502 577 = true :=
  row_decoded_column integerGrams directData pair1502 pair0577 577 pair_query0577.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1502 pair0577 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1502 pair0577 28 32 9 19 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1502.permutations
    pair_query0577.permutations (row_hnum_of_cached_queries integerGrams directData pair1502 pair0577 1502 577 206 3 8 3 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1502
    pair_query0577 holo_map206 holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 9 19 32 42 2 12 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1885 ordered_query1305 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0359 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    19 9 32 228 3 15 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1895 ordered_query0635 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 9 19 28 228 3 9 16 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2153 ordered_query1301 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    19 9 28 42 2 26 3 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2163 ordered_query0631 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0731 (by decide +kernel) )) scalar056_02)

theorem coefficient_1502_0631 :
    rowColumnCheck integerGrams directData pair1502 631 = true :=
  row_decoded_column integerGrams directData pair1502 pair0631 631 pair_query0631.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1502 pair0631 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1502 pair0631 28 32 10 16 0 0 0 0 0 pair_query1502.permutations pair_query0631.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1502 pair0631 1502 631 206 3 8 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1502 pair_query0631 holo_map206 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 10
    16 32 170 2 12 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1886 ordered_query1104 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0356 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 16 10 32 100 2 21 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1892 ordered_query0702 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0591 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 10 16 28 100 2 12 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2154 ordered_query1100
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0360 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 16 10 28 170 2 25 3 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2160 ordered_query0698 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0703 (by decide +kernel) )) scalar065_10)

theorem coefficient_1502_0688 :
    rowColumnCheck integerGrams directData pair1502 688 = true :=
  row_decoded_column integerGrams directData pair1502 pair0688 688 pair_query0688.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1502 pair0688 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1502
    pair0688 28 32 11 17 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1502.permutations pair_query0688.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1502 pair0688 1502 688 206 3 8 4 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1502 pair_query0688 holo_map206
    holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 11 17 32 162 2 12 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1887 ordered_query1171 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0359 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 17 11 32 108 3 15 4 18
    (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1893 ordered_query0769 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0274
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 11 17 28 108 3 9 16 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2155 ordered_query1167
    mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 17 11 28 162 2 26 3 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2161 ordered_query0765 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0731 (by decide +kernel) )) scalar056_06)

theorem coefficient_1502_0853 :
    rowColumnCheck integerGrams directData pair1502 853 = true :=
  row_decoded_column integerGrams directData pair1502 pair0853 853 pair_query0853.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1502 pair0853 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1502 pair0853 28 32 14 20 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1502.permutations
    pair_query0853.permutations (row_hnum_of_cached_queries integerGrams directData pair1502 pair0853 1502 853 206 3 8 6 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1502
    pair_query0853 holo_map206 holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 14 20 32 174 3 12 15 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1890 ordered_query1372 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    20 14 32 96 2 22 3 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1896 ordered_query0970 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0619 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 14 20 28 96 2 12 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2158 ordered_query1368 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0363 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 32 20 14 28 174 3 16 6 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2164 ordered_query0966 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0294 (by decide +kernel) )) scalar056_01)

theorem coefficient_1502_1385 :
    rowColumnCheck integerGrams directData pair1502 1385 = true :=
  row_decoded_column integerGrams directData pair1502 pair1385 1385 pair_query1385.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1502 pair1385 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1502
    pair1385 28 32 25 35 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1502.permutations pair_query1385.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1502 pair1385 1502 1385 206 3 8 7 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1502 pair_query1385 holo_map206
    holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 25 35 32 204 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query1901 ordered_query2377 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 35 25 32 2 1 25 22 40 1 1
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1911 ordered_query1707 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 25 35 28 2 1 32 35 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2169
    ordered_query2373 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 35 25 28 204 2 4 3 28
    1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2179 ordered_query1703 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0115
    (by decide +kernel) )) scalar056_07)

theorem coefficient_1502_1502 :
    rowColumnCheck integerGrams directData pair1502 1502 = true :=
  row_decoded_column integerGrams directData pair1502 pair1502 1502 pair_query1502.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1502 pair1502 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1502
    pair1502 28 32 28 32 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1502.permutations pair_query1502.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1502 pair1502 1502 1502 206 3 8 8 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1502 pair_query1502 holo_map206
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 32 32 0 0 28 32 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1904 ordered_query2176 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1908 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 32
    28 32 206 3 15 15 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1908 ordered_query1908 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 28 32 28 206 3 16 16 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2172
    ordered_query2172 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 32 28 28 0 0 32 28 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2176 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2172 (by decide +kernel) )) scalar056_13)

theorem coefficient_1503_0216 :
    rowColumnCheck integerGrams directData pair1503 216 = true :=
  row_decoded_column integerGrams directData pair1503 pair0216 216 pair_query0216.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1503 pair0216 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1503 pair0216 28 33 3 21 0 0 0 0 0 pair_query1503.permutations pair_query0216.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1503 pair0216 1503 216 198 3 8 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1503 pair_query0216 holo_map198 holo_dim3 holo_nums3 entry_holo3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 3
    21 33 230 3 11 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1879 ordered_query1440 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0213 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 21 3 33 32 1 25 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1897 ordered_query0234 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 3 21 28 32 1 13 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2214 ordered_query1435
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0555 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 21 3 28 230 3 16 0 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2232 ordered_query0229 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0288 (by decide +kernel) )) scalar065_10)

theorem coefficient_1503_0463 :
    rowColumnCheck integerGrams directData pair1503 463 = true :=
  row_decoded_column integerGrams directData pair1503 pair0463 463 pair_query0463.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1503 pair0463 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1503
    pair0463 28 33 7 22 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1503.permutations pair_query0463.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1503 pair0463 1503 463 198 3 8 5 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1503 pair_query0463 holo_map198
    holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 7 22 33 226 3 12 15 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query1883 ordered_query1507 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 22 7 33 36 2 22 4 28 (-1)
    1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1898 ordered_query0502 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0620 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 7 22 28 36 2 13 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2218
    ordered_query1502 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0391 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 22 7 28 226 3 16 6 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2233 ordered_query0497 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0294
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1503_0519 :
    rowColumnCheck integerGrams directData pair1503 519 = true :=
  row_decoded_column integerGrams directData pair1503 pair0519 519 pair_query0519.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1503 pair0519 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1503 pair0519 28 33 8 19 0 0 0 0 0 pair_query1503.permutations pair_query0519.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1503 pair0519 1503 519 198 3 8 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1503 pair_query0519 holo_map198 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 8
    19 33 34 1 15 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1884 ordered_query1306 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0623 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 19 8 33 228 3 15 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1895 ordered_query0569 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 8 19 28 228 3 8 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2219 ordered_query1301 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 19 8 28 34 1 33 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2230 ordered_query0564
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1325 (by decide +kernel) )) scalar065_10)

theorem coefficient_1503_0576 :
    rowColumnCheck integerGrams directData pair1503 576 = true :=
  row_decoded_column integerGrams directData pair1503 pair0576 576 pair_query0576.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1503 pair0576 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1503
    pair0576 28 33 9 18 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1503.permutations pair_query0576.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1503 pair0576 1503 576 198 3 8 4 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1503 pair_query0576 holo_map198
    holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 9 18 33 42 2 12 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1885 ordered_query1239 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0358 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 18 9 33 236 3 15 3 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1894 ordered_query0636 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0273
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 9 18 28 236 3 10 16 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2220 ordered_query1234
    mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 18 9 28 42 2 27 3 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2229 ordered_query0631 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0759 (by decide +kernel) )) scalar056_06)

theorem coefficient_1503_0632 :
    rowColumnCheck integerGrams directData pair1503 632 = true :=
  row_decoded_column integerGrams directData pair1503 pair0632 632 pair_query0632.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1503 pair0632 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1503 pair0632 28 33 10 17 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1503.permutations
    pair_query0632.permutations (row_hnum_of_cached_queries integerGrams directData pair1503 pair0632 1503 632 198 3 8 3 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1503
    pair_query0632 holo_map198 holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 10 17 33 170 2 12 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1886 ordered_query1172 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0358 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    17 10 33 108 3 15 3 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1893 ordered_query0703 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 10 17 28 108 3 10 16 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2221
    ordered_query1167 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 17 10 28 170 2 27 3 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2228 ordered_query0698 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0759
    (by decide +kernel) )) scalar056_02)

theorem coefficient_1503_0687 :
    rowColumnCheck integerGrams directData pair1503 687 = true :=
  row_decoded_column integerGrams directData pair1503 pair0687 687 pair_query0687.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1503 pair0687 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1503 pair0687 28 33 11 16 0 0 0 0 0 pair_query1503.permutations pair_query0687.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1503 pair0687 1503 687 198 3 8 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1503 pair_query0687 holo_map198 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 11
    16 33 162 2 12 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1887 ordered_query1105 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0356 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 16 11 33 100 2 21 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1892 ordered_query0770 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0592 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 11 16 28 100 2 13 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2222 ordered_query1100
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0388 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 16 11 28 162 2 25 3 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2227 ordered_query0765 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0703 (by decide +kernel) )) scalar065_10)

theorem coefficient_1503_0905 :
    rowColumnCheck integerGrams directData pair1503 905 = true :=
  row_decoded_column integerGrams directData pair1503 pair0905 905 pair_query0905.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1503 pair0905 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1503 pair0905 28 33 15 20 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1503.permutations
    pair_query0905.permutations (row_hnum_of_cached_queries integerGrams directData pair1503 pair0905 1503 905 198 3 8 6 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1503
    pair_query0905 holo_map198 holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 15 20 33 166 3 12 15 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1891 ordered_query1373 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    20 15 33 96 2 22 4 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1896 ordered_query1038 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0620 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 15 20 28 96 2 13 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2226 ordered_query1368 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0391 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 33 20 15 28 166 3 16 6 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2231 ordered_query1033 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0294 (by decide +kernel) )) scalar056_01)

theorem coefficient_1503_1426 :
    rowColumnCheck integerGrams directData pair1503 1426 = true :=
  row_decoded_column integerGrams directData pair1503 pair1426 1426 pair_query1426.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1503 pair1426 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1503
    pair1426 28 33 26 35 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1503.permutations pair_query1426.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1503 pair1426 1503 1426 198 3 8 7 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1503 pair_query1426 holo_map198
    holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 26 35 33 196 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query1902 ordered_query2378 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 35 26 33 2 1 25 23 40 1 1
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1911 ordered_query1775 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 26 35 28 2 1 33 35 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2237
    ordered_query2373 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 35 26 28 196 2 4 3 28
    1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2246 ordered_query1770 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0115
    (by decide +kernel) )) scalar056_07)

theorem coefficient_1503_1503 :
    rowColumnCheck integerGrams directData pair1503 1503 = true :=
  row_decoded_column integerGrams directData pair1503 pair1503 1503 pair_query1503.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1503 pair1503 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1503
    pair1503 28 33 28 33 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1503.permutations pair_query1503.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1503 pair1503 1503 1503 198 3 8 8 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1503 pair_query1503 holo_map198
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 33 33 0 0 28 33 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1904 ordered_query2244 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1909 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 33
    28 33 198 3 15 15 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1909 ordered_query1909 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 28 33 28 198 3 16 16 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2239
    ordered_query2239 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 33 28 28 0 0 33 28 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2244 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2239 (by decide +kernel) )) scalar056_13)

theorem coefficient_1504_0022 :
    rowColumnCheck integerGrams directData pair1504 22 = true :=
  row_decoded_column integerGrams directData pair1504 pair0022 22 pair_query0022.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1504 pair0022 23865452385123749400000000000 0 4 ((-43959003320686355992444273920) +
    ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1504 pair0022 28 34 0 22 (-43959003320686355992444273920) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) pair_query1504.permutations
    pair_query0022.permutations (row_hnum_of_cached_queries integerGrams directData pair1504 pair0022 1504 22 66 2 12 0 14 (-1) 1 43959003320686355992444273920 (-43959003320686355992444273920) _ _ IntegerQuarticData.holo2 pair_query1504
    pair_query0022 holo_map066 holo_dim2 holo_nums2 entry_holo2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 0 22 34 102 2 17 23 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query1876 ordered_query1508 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0499 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    22 0 34 36 2 22 0 28 (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query1898 ordered_query0034 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0616 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 0 22 28 36 2 17 27 28 1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query2278 ordered_query1502 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0503 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 34 22 0 28 102 2 26 0 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query2300 ordered_query0028 mixed_map102 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0728 (by decide +kernel) )) scalar056_10)

theorem coefficient_1504_0279 :
    rowColumnCheck integerGrams directData pair1504 279 = true :=
  row_decoded_column integerGrams directData pair1504 pair0279 279 pair_query0279.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1504 pair0279 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1504 pair0279 28 34 4 21 0 0 0 0 0 pair_query1504.permutations pair_query0279.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1504 pair0279 1504 279 66 2 12 9 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1504 pair_query0279 holo_map066 holo_dim2 holo_nums2 entry_holo2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    28 4 21 34 98 2 18 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1880 ordered_query1441 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0526 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 21 4 34 32 1 25 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1897 ordered_query0302 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 4 21 28 32 1 14 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2282 ordered_query1435
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0595 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 21 4 28 98 2 27 9 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2299 ordered_query0296 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0765 (by decide +kernel) )) scalar065_10)

theorem coefficient_1504_0520 :
    rowColumnCheck integerGrams directData pair1504 520 = true :=
  row_decoded_column integerGrams directData pair1504 pair0520 520 pair_query0520.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1504 pair0520 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1504 pair0520 28 34 8 20 0 0 0 0 0 pair_query1504.permutations pair_query0520.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1504 pair0520 1504 520 66 2 12 8 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1504 pair_query0520 holo_map066 holo_dim2 holo_nums2 entry_holo2_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    28 8 20 34 34 1 15 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1884 ordered_query1374 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0624
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 20 8 34 96 2 22 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1896 ordered_query0570 First066Data.first066_mixed_map096
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0624 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 8 20 28 96 2 19 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2
    ordered_query2286 ordered_query1368 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0559 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 20
    8 28 34 1 34 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2298 ordered_query0564 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1365 (by decide +kernel) ))
    scalar065_10)

theorem coefficient_1504_0742 :
    rowColumnCheck integerGrams directData pair1504 742 = true :=
  row_decoded_column integerGrams directData pair1504 pair0742 742 pair_query0742.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1504 pair0742 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1504
    pair0742 28 34 12 16 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query1504.permutations pair_query0742.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1504 pair0742 1504 742 66 2 12 1 14 (-1) 1 48757056057902854962638029692 (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query1504 pair_query0742 holo_map066
    holo_dim2 holo_nums2 entry_holo2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 12 16 34 38 2 18 20 28 1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query1888 ordered_query1106 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0524 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 16 12 34 100 2 21 9 28
    (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1892 ordered_query0838 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0597 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 12 16 28 100 2 18 24 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2290
    ordered_query1100 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 16 12 28 38 2 25 9 28
    (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2294 ordered_query0832 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0709
    (by decide +kernel) )) scalar056_00)

theorem coefficient_1504_0797 :
    rowColumnCheck integerGrams directData pair1504 797 = true :=
  row_decoded_column integerGrams directData pair1504 pair0797 797 pair_query0797.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1504 pair0797 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1504
    pair0797 28 34 13 17 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1504.permutations pair_query0797.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1504 pair0797 1504 797 66 2 12 2 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1504 pair_query0797 holo_map066
    holo_dim2 holo_nums2 entry_holo2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 13 17 34 46 3 12 14 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1889 ordered_query1173 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 17 13 34 108 3 15 6 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1893 ordered_query0905 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0276
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 13 17 28 108 3 12 16 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2291 ordered_query1167
    mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 17 13 28 46 3 17 6 18 (-1) 1 (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2295 ordered_query0899 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312 (by decide +kernel) )) scalar063_01)

theorem coefficient_1504_0851 :
    rowColumnCheck integerGrams directData pair1504 851 = true :=
  row_decoded_column integerGrams directData pair1504 pair0851 851 pair_query0851.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1504 pair0851 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1504
    pair0851 28 34 14 18 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1504.permutations pair_query0851.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1504 pair0851 1504 851 66 2 12 3 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1504 pair_query0851 holo_map066
    holo_dim2 holo_nums2 entry_holo2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 14 18 34 174 3 12 14 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1890 ordered_query1240 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 18 14 34 236 3 15 6 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1894 ordered_query0972 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0276
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 14 18 28 236 3 12 16 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2292 ordered_query1234
    mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 18 14 28 174 3 17 6 18 (-1) 1
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2296 ordered_query0966 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1504_0904 :
    rowColumnCheck integerGrams directData pair1504 904 = true :=
  row_decoded_column integerGrams directData pair1504 pair0904 904 pair_query0904.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1504 pair0904 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1504
    pair0904 28 34 15 19 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1504.permutations pair_query0904.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1504 pair0904 1504 904 66 2 12 4 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1504 pair_query0904 holo_map066
    holo_dim2 holo_nums2 entry_holo2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 15 19 34 166 3 12 14 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1891 ordered_query1307 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 19 15 34 228 3 15 6 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1895 ordered_query1039 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0276
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 15 19 28 228 3 12 16 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2293 ordered_query1301
    mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 19 15 28 166 3 17 6 18 (-1) 1
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2297 ordered_query1033 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1504_1301 :
    rowColumnCheck integerGrams directData pair1504 1301 = true :=
  row_decoded_column integerGrams directData pair1504 pair1301 1301 pair_query1301.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1504 pair1301 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1504 pair1301 28 34 23 36 0 0 0 0 0 pair_query1504.permutations pair_query1301.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1504 pair1301 1504 1301 66 2 12 10 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1504 pair_query1301 holo_map066 holo_dim2 holo_nums2 entry_holo2_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    28 23 36 34 68 1 15 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1899 ordered_query2446 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0636 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 36 23 34 6 2 22 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1912 ordered_query1575 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0636 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 23 36 28 6 2 25 27 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2301 ordered_query2440 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0727 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 36 23 28 68 1 26 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2314 ordered_query1569 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1045 (by decide +kernel) )) scalar065_10)

theorem coefficient_1504_1466 :
    rowColumnCheck integerGrams directData pair1504 1466 = true :=
  row_decoded_column integerGrams directData pair1504 pair1466 1466 pair_query1466.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1504 pair1466 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1504 pair1466 28 34 27 35 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query1504.permutations
    pair_query1466.permutations (row_hnum_of_cached_queries integerGrams directData pair1504 pair1466 1504 1466 66 2 12 13 14 (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2
    pair_query1504 pair_query1466 holo_map066 holo_dim2 holo_nums2 entry_holo2_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 27 35 34 64 1 25 26 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1903 ordered_query2379 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1026 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 35 27 34 2 1 25 24 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1911 ordered_query1843
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 27 35 28 2 1 34 35 40 1 1
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2305 ordered_query2373 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1395 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 35 27 28 64 1 36 35 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2313
    ordered_query1837 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1475 (by decide +kernel) )) scalar056_11)

theorem coefficient_1504_1504 :
    rowColumnCheck integerGrams directData pair1504 1504 = true :=
  row_decoded_column integerGrams directData pair1504 pair1504 1504 pair_query1504.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1504 pair1504 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1504
    pair1504 28 34 28 34 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query1504.permutations pair_query1504.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1504 pair1504 1504 1504 66 2 12 12 14 (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query1504 pair_query1504 holo_map066
    holo_dim2 holo_nums2 entry_holo2_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 34 34 0 0 28 34 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query1904 ordered_query2312 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1910 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 34
    28 34 66 2 22 22 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query1910 ordered_query1910 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0638 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 28 34 28 66 2 27 27 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query2306
    ordered_query2306 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0783 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 34 28 28 0 0 34 28 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query2312 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2306 (by decide +kernel) )) scalar056_15)

theorem coefficient_1504_1538 :
    rowColumnCheck integerGrams directData pair1504 1538 = true :=
  row_decoded_column integerGrams directData pair1504 pair1538 1538 pair_query1538.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1504 pair1538 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1504 pair1538 28 34 29 30 0 0 0 0 0 pair_query1504.permutations pair_query1538.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1504 pair1538 1504 1538 66 2 12 11 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1504 pair_query1538 holo_map066 holo_dim2 holo_nums2 entry_holo2_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    28 29 30 34 4 1 25 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1905 ordered_query2044 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1006 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 30 29 34 70 2 21 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1906 ordered_query1977 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0611 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 29 30 28 70 2 26 24 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2307 ordered_query2038 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0752 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 30 29 28 4 1 16 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2308 ordered_query1971 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0675 (by decide +kernel) )) scalar065_10)

theorem coefficient_1504_1979 :
    rowColumnCheck integerGrams directData pair1504 1979 = true :=
  row_decoded_column integerGrams directData pair1504 pair1979 1979 pair_query1979.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1504 pair1979 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1504
    pair1979 28 34 43 44 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1504.permutations pair_query1979.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1504 pair1979 1504 1979 66 2 12 5 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1504 pair_query1979 holo_map066
    holo_dim2 holo_nums2 entry_holo2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 43 44 34 39 3 3 12 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1919 ordered_query2982 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 44 43 34 101 3 5 10 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1920 ordered_query2915 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 43 44 28 101 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2321
    ordered_query2976 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 44 43 28 39 3 6 10 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2322 ordered_query2909 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1504_2174 :
    rowColumnCheck integerGrams directData pair1504 2174 = true :=
  row_decoded_column integerGrams directData pair1504 pair2174 2174 pair_query2174.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1504 pair2174 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1504
    pair2174 28 34 53 54 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1504.permutations pair_query2174.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1504 pair2174 1504 2174 66 2 12 6 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1504 pair_query2174 holo_map066
    holo_dim2 holo_nums2 entry_holo2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 53 54 34 55 3 3 12 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1929 ordered_query3652 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 54 53 34 117 3 5 10 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1930 ordered_query3585 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 53 54 28 117 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2331
    ordered_query3646 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 54 53 28 55 3 6 10 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2332 ordered_query3579 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1504_2269 :
    rowColumnCheck integerGrams directData pair1504 2269 = true :=
  row_decoded_column integerGrams directData pair1504 pair2269 2269 pair_query2269.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1504 pair2269 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1504
    pair2269 28 34 63 64 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1504.permutations pair_query2269.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1504 pair2269 1504 2269 66 2 12 7 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1504 pair_query2269 holo_map066
    holo_dim2 holo_nums2 entry_holo2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 63 64 34 54 3 3 12 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1939 ordered_query4322 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 64
    63 34 116 3 5 10 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1940 ordered_query4255 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 63 64 28 116 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920
    IntegerQuarticData.mixed3 ordered_query2341 ordered_query4316 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 34 64 63 28 54 3 6 10 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2342 ordered_query4249 First066Data.first066_mixed_map054
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_01)

theorem coefficient_1505_0016 :
    rowColumnCheck integerGrams directData pair1505 16 = true :=
  row_decoded_column integerGrams directData pair1505 pair0016 16 pair_query0016.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1505 pair0016 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1505 pair0016 28 35 0 16 0 0 0 0 0 pair_query1505.permutations pair_query0016.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1505 pair0016 1505 16 2 1 15 0 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1505 pair_query0016 holo_map002 holo_dim1 holo_nums1 entry_holo1_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 0 16
    35 102 2 17 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1876 ordered_query1107 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0496 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 16 0 35 100 2 21 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1892 ordered_query0035 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0588 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 0 16 28 100 2 17 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2345 ordered_query1100
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0500 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 16 0 28 102 2 25 0 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2361 ordered_query0028 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0700 (by decide +kernel) )) scalar065_10)

theorem coefficient_1505_0083 :
    rowColumnCheck integerGrams directData pair1505 83 = true :=
  row_decoded_column integerGrams directData pair1505 pair0083 83 pair_query0083.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1505 pair0083 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1505 pair0083 28 35 1 17 0 0 0 0 0 pair_query1505.permutations pair_query0083.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1505 pair0083 1505 83 2 1 15 1 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1505 pair_query0083 holo_map002 holo_dim1 holo_nums1 entry_holo1_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 1 17
    35 110 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1877 ordered_query1174 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 17 1 35 108 3 15 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1893 ordered_query0102 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 1 17 28 108 3 11 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2346 ordered_query1167 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 17 1 28 110 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2362 ordered_query0095 mixed_map110
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_1505_0149 :
    rowColumnCheck integerGrams directData pair1505 149 = true :=
  row_decoded_column integerGrams directData pair1505 pair0149 149 pair_query0149.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1505 pair0149 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1505 pair0149 28 35 2 18 0 0 0 0 0 pair_query1505.permutations pair_query0149.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1505 pair0149 1505 149 2 1 15 2 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1505 pair_query0149 holo_map002 holo_dim1 holo_nums1 entry_holo1_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 2
    18 35 238 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1878 ordered_query1241 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 18 2 35 236 3 15 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1894 ordered_query0169 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 2 18 28 236 3 11 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2347 ordered_query1234 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 18 2 28 238 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2363 ordered_query0162 mixed_map238
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_1505_0214 :
    rowColumnCheck integerGrams directData pair1505 214 = true :=
  row_decoded_column integerGrams directData pair1505 pair0214 214 pair_query0214.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1505 pair0214 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1505 pair0214 28 35 3 19 0 0 0 0 0 pair_query1505.permutations pair_query0214.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1505 pair0214 1505 214 2 1 15 3 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1505 pair_query0214 holo_map002 holo_dim1 holo_nums1 entry_holo1_0303 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 3
    19 35 230 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1879 ordered_query1308 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 19 3 35 228 3 15 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1895 ordered_query0236 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 3 19 28 228 3 11 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2348 ordered_query1301 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 19 3 28 230 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2364 ordered_query0229 mixed_map230
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_1505_0278 :
    rowColumnCheck integerGrams directData pair1505 278 = true :=
  row_decoded_column integerGrams directData pair1505 pair0278 278 pair_query0278.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1505 pair0278 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1505 pair0278 28 35 4 20 0 0 0 0 0 pair_query1505.permutations pair_query0278.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1505 pair0278 1505 278 2 1 15 4 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1505 pair_query0278 holo_map002 holo_dim1 holo_nums1 entry_holo1_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 4
    20 35 98 2 18 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1880 ordered_query1375 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0527 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 20 4 35 96 2 22 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1896 ordered_query0303 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0625 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 4 20 28 96 2 18 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2349 ordered_query1368
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0531 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 20 4 28 98 2 26 9 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2365 ordered_query0296 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0737 (by decide +kernel) )) scalar065_10)

theorem coefficient_1505_0521 :
    rowColumnCheck integerGrams directData pair1505 521 = true :=
  row_decoded_column integerGrams directData pair1505 pair0521 521 pair_query0521.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1505 pair0521 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1505 pair0521 28 35 8 21 0 0 0 0 0 pair_query1505.permutations pair_query0521.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1505 pair0521 1505 521 2 1 15 5 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1505 pair_query0521 holo_map002 holo_dim1 holo_nums1 entry_holo1_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 8
    21 35 34 1 15 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1884 ordered_query1442 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0625 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 21 8 35 32 1 25 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1897 ordered_query0571 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 8 21 28 32 1 15 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2353 ordered_query1435
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0635 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 21 8 28 34 1 35 5 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2366 ordered_query0564 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1405 (by decide +kernel) )) scalar065_10)

theorem coefficient_1505_0748 :
    rowColumnCheck integerGrams directData pair1505 748 = true :=
  row_decoded_column integerGrams directData pair1505 pair0748 748 pair_query0748.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1505 pair0748 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1505 pair0748 28 35 12 22 0 0 0 0 0 pair_query1505.permutations pair_query0748.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1505 pair0748 1505 748 2 1 15 6 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1505 pair_query0748 holo_map002 holo_dim1 holo_nums1 entry_holo1_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 12
    22 35 38 2 18 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1888 ordered_query1509 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0527 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 22 12 35 36 2 22 9 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1898 ordered_query0839 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0625 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 12 22 28 36 2 18 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2357 ordered_query1502
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0531 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 22 12 28 38 2 26 9 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2367 ordered_query0832 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0737 (by decide +kernel) )) scalar065_10)

theorem coefficient_1505_1295 :
    rowColumnCheck integerGrams directData pair1505 1295 = true :=
  row_decoded_column integerGrams directData pair1505 pair1295 1295 pair_query1295.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1505 pair1295 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1505 pair1295 28 35 23 30 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query1505.permutations
    pair_query1295.permutations (row_hnum_of_cached_queries integerGrams directData pair1505 pair1295 1505 1295 2 1 15 10 20 1 1 (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1 pair_query1505
    pair_query1295 holo_map002 holo_dim1 holo_nums1 entry_holo1_0310 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 23 30 35 68 1 15 6 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180)
    IntegerQuarticData.mixed1 ordered_query1899 ordered_query2045 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0606 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    30 23 35 70 2 21 20 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query1906 ordered_query1576 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0608 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 23 30 28 70 2 25 24 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query2368
    ordered_query2038 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0724 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 30 23 28 68 1 16 5 40 1 1
    (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query2375 ordered_query1569 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0645
    (by decide +kernel) )) scalar065_11)

theorem coefficient_1505_1339 :
    rowColumnCheck integerGrams directData pair1505 1339 = true :=
  row_decoded_column integerGrams directData pair1505 pair1339 1339 pair_query1339.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1505 pair1339 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1505 pair1339 28 35 24 31 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1505.permutations
    pair_query1339.permutations (row_hnum_of_cached_queries integerGrams directData pair1505 pair1339 1505 1339 2 1 15 11 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query1505
    pair_query1339 holo_map002 holo_dim1 holo_nums1 entry_holo1_0311 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 24 31 35 76 2 12 4 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query1900 ordered_query2112 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0340 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    31 24 35 78 3 15 14 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1907 ordered_query1643 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 24 31 28 78 3 17 16 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2369
    ordered_query2105 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 31 24 28 76 2 13 3 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2376 ordered_query1636 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0367
    (by decide +kernel) )) scalar065_12)

theorem coefficient_1505_1382 :
    rowColumnCheck integerGrams directData pair1505 1382 = true :=
  row_decoded_column integerGrams directData pair1505 pair1382 1382 pair_query1382.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1505 pair1382 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1505 pair1382 28 35 25 32 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1505.permutations
    pair_query1382.permutations (row_hnum_of_cached_queries integerGrams directData pair1505 pair1382 1505 1382 2 1 15 12 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query1505
    pair_query1382 holo_map002 holo_dim1 holo_nums1 entry_holo1_0312 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 25 32 35 204 2 12 4 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query1901 ordered_query2179 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0340 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    32 25 35 206 3 15 14 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1908 ordered_query1710 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 25 32 28 206 3 17 16 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2370
    ordered_query2172 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 32 25 28 204 2 13 3 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2377 ordered_query1703 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0367
    (by decide +kernel) )) scalar065_12)

theorem coefficient_1505_1424 :
    rowColumnCheck integerGrams directData pair1505 1424 = true :=
  row_decoded_column integerGrams directData pair1505 pair1424 1424 pair_query1424.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1505 pair1424 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1505 pair1424 28 35 26 33 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1505.permutations
    pair_query1424.permutations (row_hnum_of_cached_queries integerGrams directData pair1505 pair1424 1505 1424 2 1 15 13 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query1505
    pair_query1424 holo_map002 holo_dim1 holo_nums1 entry_holo1_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 26 33 35 196 2 12 4 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query1902 ordered_query2246 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0340 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    33 26 35 198 3 15 14 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1909 ordered_query1777 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 26 33 28 198 3 17 16 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2371
    ordered_query2239 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 33 26 28 196 2 13 3 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2378 ordered_query1770 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0367
    (by decide +kernel) )) scalar065_12)

theorem coefficient_1505_1465 :
    rowColumnCheck integerGrams directData pair1505 1465 = true :=
  row_decoded_column integerGrams directData pair1505 pair1465 1465 pair_query1465.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1505 pair1465 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1505 pair1465 28 35 27 34 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1505.permutations
    pair_query1465.permutations (row_hnum_of_cached_queries integerGrams directData pair1505 pair1465 1505 1465 2 1 15 14 20 1 1 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1505
    pair_query1465 holo_map002 holo_dim1 holo_nums1 entry_holo1_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 27 34 35 64 1 25 36 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1903 ordered_query2313 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    34 27 35 66 2 22 23 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1910 ordered_query1844 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0639 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 27 34 28 66 2 26 27 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query2372 ordered_query2306 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0755 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    34 27 28 64 1 26 35 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query2379 ordered_query1837 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1075 (by decide +kernel) )) scalar065_13)

theorem coefficient_1505_1505 :
    rowColumnCheck integerGrams directData pair1505 1505 = true :=
  row_decoded_column integerGrams directData pair1505 pair1505 1505 pair_query1505.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1505 pair1505 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1505
    pair1505 28 35 28 35 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query1505.permutations pair_query1505.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1505 pair1505 1505 1505 2 1 15 15 20 1 1 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query1505 pair_query1505 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 35 35 0 0 28 35 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query1904 ordered_query2380 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1911 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 35
    28 35 2 1 25 25 40 1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query1911 ordered_query1911 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 28 35 28 2 1 35 35 40 1 1 80945875116432414154665679080 80945875116432414154665679080
    IntegerQuarticData.mixed1 ordered_query2373 ordered_query2373 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1435 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 35 28 28 0 0 35 28 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query2380 ordered_query1904 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2373 (by decide +kernel) )) scalar065_14)

theorem coefficient_1505_1544 :
    rowColumnCheck integerGrams directData pair1505 1544 = true :=
  row_decoded_column integerGrams directData pair1505 pair1544 1544 pair_query1544.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1505 pair1544 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1505 pair1544 28 35 29 36 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1505.permutations
    pair_query1544.permutations (row_hnum_of_cached_queries integerGrams directData pair1505 pair1544 1505 1544 2 1 15 16 20 1 1 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1505
    pair_query1544 holo_map002 holo_dim1 holo_nums1 entry_holo1_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 29 36 35 4 1 25 36 40 1 1 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1905 ordered_query2447 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    36 29 35 6 2 22 23 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1912 ordered_query1978 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0639 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 29 36 28 6 2 26 27 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query2374
    ordered_query2440 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0755 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 36 29 28 4 1 26 35 40 1 1
    22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query2381 ordered_query1971 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1075
    (by decide +kernel) )) scalar065_13)

theorem coefficient_1505_1820 :
    rowColumnCheck integerGrams directData pair1505 1820 = true :=
  row_decoded_column integerGrams directData pair1505 pair1820 1820 pair_query1820.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1505 pair1820 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1505 pair1820 28 35 37 44 0 0 0 0 0 pair_query1505.permutations pair_query1820.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1505 pair1820 1505 1820 2 1 15 7 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1505 pair_query1820 holo_map002 holo_dim1 holo_nums1 entry_holo1_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 37
    44 35 103 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1913 ordered_query2983 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 44 37 35 101 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1920 ordered_query2514 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 37 44 28 101 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2382 ordered_query2976
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 44 37 28 103 3 6 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2389 ordered_query2507 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_1505_2026 :
    rowColumnCheck integerGrams directData pair1505 2026 = true :=
  row_decoded_column integerGrams directData pair1505 pair2026 2026 pair_query2026.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1505 pair2026 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1505 pair2026 28 35 45 46 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1505.permutations
    pair_query2026.permutations (row_hnum_of_cached_queries integerGrams directData pair1505 pair2026 1505 2026 2 1 15 17 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query1505
    pair_query2026 holo_map002 holo_dim1 holo_nums1 entry_holo1_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 45 46 35 69 2 6 16 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query1921 ordered_query3117 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    46 45 35 71 3 5 12 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1922 ordered_query3050 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 45 46 28 71 3 6 13 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2390
    ordered_query3110 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 46 45 28 69 2 7 15 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2391 ordered_query3043 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0211
    (by decide +kernel) )) scalar065_12)

theorem coefficient_1505_2075 :
    rowColumnCheck integerGrams directData pair1505 2075 = true :=
  row_decoded_column integerGrams directData pair1505 pair2075 2075 pair_query2075.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1505 pair2075 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1505 pair2075 28 35 47 54 0 0 0 0 0 pair_query1505.permutations pair_query2075.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1505 pair2075 1505 2075 2 1 15 8 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1505 pair_query2075 holo_map002 holo_dim1 holo_nums1 entry_holo1_0308 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 47
    54 35 119 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1923 ordered_query3653 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 54 47 35 117 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1930 ordered_query3184 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 47 54 28 117 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2392 ordered_query3646
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 54 47 28 119 3 6 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2399 ordered_query3177 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_1505_2201 :
    rowColumnCheck integerGrams directData pair1505 2201 = true :=
  row_decoded_column integerGrams directData pair1505 pair2201 2201 pair_query2201.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1505 pair2201 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1505 pair2201 28 35 55 56 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1505.permutations
    pair_query2201.permutations (row_hnum_of_cached_queries integerGrams directData pair1505 pair2201 1505 2201 2 1 15 18 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query1505
    pair_query2201 holo_map002 holo_dim1 holo_nums1 entry_holo1_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 55 56 35 85 2 6 16 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query1931 ordered_query3787 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    56 55 35 87 3 5 12 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1932 ordered_query3720 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 55 56 28 87 3 6 13 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2400
    ordered_query3780 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 56 55 28 85 2 7 15 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2401 ordered_query3713 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0211
    (by decide +kernel) )) scalar065_12)

theorem coefficient_1505_2230 :
    rowColumnCheck integerGrams directData pair1505 2230 = true :=
  row_decoded_column integerGrams directData pair1505 pair2230 2230 pair_query2230.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1505 pair2230 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1505 pair2230 28 35 57 64 0 0 0 0 0 pair_query1505.permutations pair_query2230.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1505 pair2230 1505 2230 2 1 15 9 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1505 pair_query2230 holo_map002 holo_dim1 holo_nums1 entry_holo1_0309 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 57
    64 35 118 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1933 ordered_query4323 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 64 57 35 116 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1940 ordered_query3854 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 57 64 28 116 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2402 ordered_query4316
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 64 57 28 118 3 6 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2409 ordered_query3847 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
