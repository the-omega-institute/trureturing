/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First021/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First021/ColumnBatches/Batch001.coefficient_1199_0530
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1199_0530 :
    rowColumnCheck integerGrams directData pair1199 530 = true :=
  row_decoded_column integerGrams directData pair1199 pair0530 530 pair_query0530.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1199 pair0530 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1199 pair0530 21 23 8 30 0 0 0 0 0 pair_query1199.permutations pair_query0530.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1199 pair0530 1199 530 100 2 10 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1199 pair_query0530 holo_map100 holo_dim2 holo_nums2 entry_holo2_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    21 8 30 23 2 1 15 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1415 ordered_query2033 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0630 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 30 8 23 102 2 21 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1437 ordered_query0559 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0589 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 8 30 21 102 2 10 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1549 ordered_query2031 mixed_map102 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 30 8 21 2 1 20 5 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1571 ordered_query0557
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0805 (by decide +kernel) )) scalar065_10)

theorem coefficient_1199_0589 :
    rowColumnCheck integerGrams directData pair1199 589 = true :=
  row_decoded_column integerGrams directData pair1199 pair0589 589 pair_query0589.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1199 pair0589 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1199 pair0589 21 23 9 31 0 0 0 0 0 pair_query1199.permutations pair_query0589.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1199 pair0589 1199 589 100 2 10 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1199 pair_query0589 holo_map100 holo_dim2 holo_nums2 entry_holo2_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    21 9 31 23 10 2 12 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1416 ordered_query2100 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0361 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 31 9 23 110 3 15 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1438 ordered_query0626 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 9 31 21 110 3 7 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1550 ordered_query2098 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 31 9 21 10 2 20 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1572 ordered_query0624 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0563 (by decide +kernel) )) scalar065_10)

theorem coefficient_1199_0647 :
    rowColumnCheck integerGrams directData pair1199 647 = true :=
  row_decoded_column integerGrams directData pair1199 pair0647 647 pair_query0647.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1199 pair0647 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1199 pair0647 21 23 10 32 0 0 0 0 0 pair_query1199.permutations pair_query0647.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1199 pair0647 1199 647 100 2 10 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1199 pair_query0647 holo_map100 holo_dim2 holo_nums2 entry_holo2_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    21 10 32 23 138 2 12 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1417 ordered_query2167 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0361 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 32 10 23 238 3 15 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1439 ordered_query0693 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 10 32 21 238 3 7 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1551 ordered_query2165 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 32 10 21 138 2 20 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1573 ordered_query0691 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0563 (by decide +kernel) )) scalar065_10)

theorem coefficient_1199_0704 :
    rowColumnCheck integerGrams directData pair1199 704 = true :=
  row_decoded_column integerGrams directData pair1199 pair0704 704 pair_query0704.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1199 pair0704 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1199 pair0704 21 23 11 33 0 0 0 0 0 pair_query1199.permutations pair_query0704.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1199 pair0704 1199 704 100 2 10 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1199 pair_query0704 holo_map100 holo_dim2 holo_nums2 entry_holo2_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    21 11 33 23 130 2 12 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1418 ordered_query2234 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0361 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 33 11 23 230 3 15 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1440 ordered_query0760 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 11 33 21 230 3 7 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1552 ordered_query2232 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 33 11 21 130 2 20 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1574 ordered_query0758 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0563 (by decide +kernel) )) scalar065_10)

theorem coefficient_1199_0760 :
    rowColumnCheck integerGrams directData pair1199 760 = true :=
  row_decoded_column integerGrams directData pair1199 pair0760 760 pair_query0760.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1199 pair0760 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1199 pair0760 21 23 12 34 181455657647865285794310501300 (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165) pair_query1199.permutations
    pair_query0760.permutations (row_hnum_of_cached_queries integerGrams directData pair1199 pair0760 1199 760 100 2 10 9 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query1199
    pair_query0760 holo_map100 holo_dim2 holo_nums2 entry_holo2_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 12 34 23 6 2 18 25 28 1 1 (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query1419 ordered_query2301 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0529 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    34 12 23 98 2 22 1 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query1441 ordered_query0827 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0617 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 12 34 21 98 2 10 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query1553
    ordered_query2299 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 34 12 21 6 2 20 9 28 1 1
    (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query1575 ordered_query0825 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0569
    (by decide +kernel) )) scalar056_03)

theorem coefficient_1199_0964 :
    rowColumnCheck integerGrams directData pair1199 964 = true :=
  row_decoded_column integerGrams directData pair1199 pair0964 964 pair_query0964.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1199 pair0964 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1199 pair0964 21 23 16 28 (-184442809528552495319483134050) 56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365 pair_query1199.permutations
    pair_query0964.permutations (row_hnum_of_cached_queries integerGrams directData pair1199 pair0964 1199 964 100 2 10 11 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query1199 pair_query0964 holo_map100 holo_dim2 holo_nums2 entry_holo2_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 16 28 23 68 1 14 15 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query1423 ordered_query1899 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0575 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 28 16 23 32 1 35 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1435 ordered_query1095
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1430 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 16 28 21 32 1 20 25 40 (-1) (-1)
    (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1557 ordered_query1897 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0825 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 28 16 21 68 1 5 4 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query1569
    ordered_query1093 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0204 (by decide +kernel) )) scalar056_09)

theorem coefficient_1199_1159 :
    rowColumnCheck integerGrams directData pair1199 1159 = true :=
  row_decoded_column integerGrams directData pair1199 pair1159 1159 pair_query1159.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1199 pair1159 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1199 pair1159 21 23 20 29 0 0 0 0 0 pair_query1199.permutations pair_query1159.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1199 pair1159 1199 1159 100 2 10 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1199 pair_query1159 holo_map100 holo_dim2 holo_nums2 entry_holo2_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    21 20 29 23 64 1 24 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1427 ordered_query1966 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0975 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 29 20 23 36 2 26 25 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1436 ordered_query1363 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0753 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 20 29 21 36 2 20 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1561 ordered_query1964
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0583 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 29 20 21 64 1 5 34 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query1570 ordered_query1361 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0234 (by decide +kernel) )) scalar065_10)

theorem coefficient_1199_1199 :
    rowColumnCheck integerGrams directData pair1199 1199 = true :=
  row_decoded_column integerGrams directData pair1199 pair1199 1199 pair_query1199.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1199 pair1199 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1199 pair1199 21 23 21 23 189990869593946265238772052675 (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980) pair_query1199.permutations
    pair_query1199.permutations (row_hnum_of_cached_queries integerGrams directData pair1199 pair1199 1199 1199 100 2 10 10 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2
    pair_query1199 pair_query1199 holo_map100 holo_dim2 holo_nums2 entry_holo2_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 23 23 0 0 21 23 67 1 1 (-15543278036608574194811848980)
    (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query1428 ordered_query1564 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1430 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 23 21 23 100 2 25 25 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query1430 ordered_query1430
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0725 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 21 23 21 100 2 20 20 28 (-1) (-1)
    63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query1562 ordered_query1562 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0580 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 23 21 21 0 0 23 21 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query1564
    ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1562 (by decide +kernel) )) scalar056_14)

theorem coefficient_1199_1248 :
    rowColumnCheck integerGrams directData pair1199 1248 = true :=
  row_decoded_column integerGrams directData pair1199 pair1248 1248 pair_query1248.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1199 pair1248 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1199 pair1248 21 23 22 27 0 0 0 0 0 pair_query1199.permutations pair_query1248.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1199 pair1248 1199 1248 100 2 10 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1199 pair_query1248 holo_map100 holo_dim2 holo_nums2 entry_holo2_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    21 22 27 23 4 1 24 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1429 ordered_query1832 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0975 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 27 22 23 96 2 26 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1434 ordered_query1497 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0753 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 22 27 21 96 2 20 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1563 ordered_query1830
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0583 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 27 22 21 4 1 5 34 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query1568 ordered_query1495 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0234 (by decide +kernel) )) scalar065_10)

theorem coefficient_1199_1957 :
    rowColumnCheck integerGrams directData pair1199 1957 = true :=
  row_decoded_column integerGrams directData pair1199 pair1957 1957 pair_query1957.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1199 pair1957 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1199 pair1957 21 23 42 46 0 0 0 0 0 pair_query1199.permutations pair_query1957.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1199 pair1957 1199 1957 100 2 10 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1199 pair_query1957 holo_map100 holo_dim2 holo_nums2 entry_holo2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    21 42 46 23 3 2 6 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1449 ordered_query3105 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 46 42 23 103 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1453 ordered_query2837 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 42 46 21 103 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1583 ordered_query3103 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 46 42 21 3 2 8 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1587 ordered_query2835
    First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )) scalar065_10)

theorem coefficient_1199_2162 :
    rowColumnCheck integerGrams directData pair1199 2162 = true :=
  row_decoded_column integerGrams directData pair1199 pair2162 2162 pair_query2162.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1199 pair2162 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1199 pair2162 21 23 52 56 0 0 0 0 0 pair_query1199.permutations pair_query2162.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1199 pair2162 1199 2162 100 2 10 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1199 pair_query2162 holo_map100 holo_dim2 holo_nums2 entry_holo2_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    21 52 56 23 19 2 6 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1459 ordered_query3775 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 56 52 23 119 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1463 ordered_query3507 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 52 56 21 119 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1593 ordered_query3773 mixed_map119 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 56 52 21 19 2 8 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1597 ordered_query3505
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )) scalar065_10)

theorem coefficient_1199_2267 :
    rowColumnCheck integerGrams directData pair1199 2267 = true :=
  row_decoded_column integerGrams directData pair1199 pair2267 2267 pair_query2267.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1199 pair2267 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1199 pair2267 21 23 62 66 0 0 0 0 0 pair_query1199.permutations pair_query2267.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1199 pair2267 1199 2267 100 2 10 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1199 pair_query2267 holo_map100 holo_dim2 holo_nums2 entry_holo2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    21 62 66 23 18 2 6 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1469 ordered_query4445 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 66 62 23 118 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1473 ordered_query4177 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 62 66 21 118 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1603 ordered_query4443
    First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 66 62 21 18 2 8 15 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1607 ordered_query4175 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )) scalar065_10)

theorem coefficient_1200_0101 :
    rowColumnCheck integerGrams directData pair1200 101 = true :=
  row_decoded_column integerGrams directData pair1200 pair0101 101 pair_query0101.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1200 pair0101 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1200 pair0101 21 24 1 35 0 0 0 0 0 pair_query1200.permutations pair_query0101.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1200 pair0101 1200 101 108 3 7 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1200 pair_query0101 holo_map108 holo_dim3 holo_nums3 entry_holo3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    1 35 24 78 3 11 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1408 ordered_query2369 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0215 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 35 1 24 34 1 25 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1442 ordered_query0091 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 1 35 21 34 1 11 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1609 ordered_query2366
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0475 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 35 1 21 78 3 14 0 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1643 ordered_query0088 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0252 (by decide +kernel) )) scalar065_10)

theorem coefficient_1200_0356 :
    rowColumnCheck integerGrams directData pair1200 356 = true :=
  row_decoded_column integerGrams directData pair1200 pair0356 356 pair_query0356.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1200 pair0356 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1200
    pair0356 21 24 5 36 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1200.permutations pair_query0356.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1200 pair0356 1200 356 108 3 7 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1200 pair_query0356
    holo_map108 holo_dim3 holo_nums3 entry_holo3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 5 36 24 74 3 12 17 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query1412 ordered_query2436 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    36 5 24 38 2 22 2 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1443 ordered_query0359 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0618 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 5 36 21 38 2 11 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1613
    ordered_query2433 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0335 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 36 5 21 74 3 14 6 18 1 (-1)
    (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1644 ordered_query0356 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0258
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1200_0531 :
    rowColumnCheck integerGrams directData pair1200 531 = true :=
  row_decoded_column integerGrams directData pair1200 pair0531 531 pair_query0531.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1200 pair0531 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1200 pair0531 21 24 8 31 0 0 0 0 0 pair_query1200.permutations pair_query0531.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1200 pair0531 1200 531 108 3 7 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1200 pair_query0531 holo_map108 holo_dim3 holo_nums3 entry_holo3_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    8 31 24 2 1 15 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1415 ordered_query2101 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0631 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 31 8 24 110 3 15 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1438 ordered_query0560 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 8 31 21 110 3 8 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1616 ordered_query2098 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 31 8 21 2 1 21 5 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1639 ordered_query0557
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0845 (by decide +kernel) )) scalar065_10)

theorem coefficient_1200_0588 :
    rowColumnCheck integerGrams directData pair1200 588 = true :=
  row_decoded_column integerGrams directData pair1200 pair0588 588 pair_query0588.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1200 pair0588 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1200 pair0588 21 24 9 30 0 0 0 0 0 pair_query1200.permutations pair_query0588.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1200 pair0588 1200 588 108 3 7 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1200 pair_query0588 holo_map108 holo_dim3 holo_nums3 entry_holo3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    9 30 24 10 2 12 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1416 ordered_query2034 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0360 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 30 9 24 102 2 21 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1437 ordered_query0627 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0590 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 9 30 21 102 2 11 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1617 ordered_query2031 mixed_map102 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0332 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 30 9 21 10 2 21 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1638 ordered_query0624 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0591 (by decide +kernel) )) scalar065_10)

theorem coefficient_1200_0648 :
    rowColumnCheck integerGrams directData pair1200 648 = true :=
  row_decoded_column integerGrams directData pair1200 pair0648 648 pair_query0648.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1200 pair0648 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1200
    pair0648 21 24 10 33 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1200.permutations pair_query0648.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1200 pair0648 1200 648 108 3 7 3 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1200 pair_query0648 holo_map108
    holo_dim3 holo_nums3 entry_holo3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 10 33 24 138 2 12 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1417 ordered_query2235 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0363 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 33 10 24 230 3 15 3 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1440 ordered_query0694 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0273
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 10 33 21 230 3 10 16 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1618 ordered_query2232
    mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 33 10 21 138 2 22 3 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1641 ordered_query0691 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0619 (by decide +kernel) )) scalar056_06)

theorem coefficient_1200_0703 :
    rowColumnCheck integerGrams directData pair1200 703 = true :=
  row_decoded_column integerGrams directData pair1200 pair0703 703 pair_query0703.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1200 pair0703 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1200 pair0703 21 24 11 32 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1200.permutations
    pair_query0703.permutations (row_hnum_of_cached_queries integerGrams directData pair1200 pair0703 1200 703 108 3 7 4 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1200
    pair_query0703 holo_map108 holo_dim3 holo_nums3 entry_holo3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 11 32 24 130 2 12 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1418 ordered_query2168 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0362 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    32 11 24 238 3 15 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1439 ordered_query0761 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 11 32 21 238 3 9 16 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1619 ordered_query2165 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24
    32 11 21 130 2 23 3 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1640 ordered_query0758 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0647 (by decide +kernel) )) scalar056_02)

theorem coefficient_1200_0814 :
    rowColumnCheck integerGrams directData pair1200 814 = true :=
  row_decoded_column integerGrams directData pair1200 pair0814 814 pair_query0814.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1200 pair0814 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1200 pair0814 21 24 13 34 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1200.permutations
    pair_query0814.permutations (row_hnum_of_cached_queries integerGrams directData pair1200 pair0814 1200 814 108 3 7 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1200
    pair_query0814 holo_map108 holo_dim3 holo_nums3 entry_holo3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 13 34 24 14 3 12 17 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1420 ordered_query2302 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    34 13 24 98 2 22 2 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1441 ordered_query0895 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0618 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 13 34 21 98 2 11 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1621
    ordered_query2299 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0335 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 34 13 21 14 3 14 6 18 1 1
    (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1642 ordered_query0892 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0258
    (by decide +kernel) )) scalar056_01)

theorem coefficient_1200_1014 :
    rowColumnCheck integerGrams directData pair1200 1014 = true :=
  row_decoded_column integerGrams directData pair1200 pair1014 1014 pair_query1014.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1200 pair1014 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1200
    pair1014 21 24 17 28 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1200.permutations pair_query1014.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1200 pair1014 1200 1014 108 3 7 8 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1200 pair_query1014
    holo_map108 holo_dim3 holo_nums3 entry_holo3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 17 28 24 76 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query1424 ordered_query1900 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    28 17 24 32 1 35 31 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1435 ordered_query1163 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1431 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 17 28 21 32 1 21 25 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1625 ordered_query1897 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0865 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 24 28 17 21 76 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1636 ordered_query1160 mixed_map076 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0086 (by decide +kernel) )) scalar056_07)

theorem coefficient_1200_1200 :
    rowColumnCheck integerGrams directData pair1200 1200 = true :=
  row_decoded_column integerGrams directData pair1200 pair1200 1200 pair_query1200.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1200 pair1200 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1200
    pair1200 21 24 21 24 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1200.permutations pair_query1200.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1200 pair1200 1200 1200 108 3 7 7 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1200 pair_query1200 holo_map108
    holo_dim3 holo_nums3 entry_holo3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 24 24 0 0 21 24 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1428 ordered_query1632 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1431 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 24
    21 24 108 3 17 17 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1431 ordered_query1431 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 21 24 21 108 3 14 14 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1629
    ordered_query1629 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 24 21 21 0 0 24 21 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1632 ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1629 (by decide +kernel) )) scalar056_13)

theorem coefficient_1201_0166 :
    rowColumnCheck integerGrams directData pair1201 166 = true :=
  row_decoded_column integerGrams directData pair1201 pair0166 166 pair_query0166.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1201 pair0166 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1201 pair0166 21 25 2 35 0 0 0 0 0 pair_query1201.permutations pair_query0166.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1201 pair0166 1201 166 236 3 7 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1201 pair_query0166 holo_map236 holo_dim3 holo_nums3 entry_holo3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    2 35 25 206 3 11 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1409 ordered_query2370 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0215 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 35 2 25 34 1 25 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1442 ordered_query0159 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 2 35 21 34 1 12 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1677 ordered_query2366
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 35 2 21 206 3 14 0 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1710 ordered_query0155 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0252 (by decide +kernel) )) scalar065_10)

theorem coefficient_1201_0417 :
    rowColumnCheck integerGrams directData pair1201 417 = true :=
  row_decoded_column integerGrams directData pair1201 pair0417 417 pair_query0417.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1201 pair0417 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1201
    pair0417 21 25 6 36 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1201.permutations pair_query0417.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1201 pair0417 1201 417 236 3 7 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1201 pair_query0417
    holo_map236 holo_dim3 holo_nums3 entry_holo3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 6 36 25 202 3 12 17 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query1413 ordered_query2437 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    36 6 25 38 2 22 3 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1443 ordered_query0427 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0619 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 6 36 21 38 2 12 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1681
    ordered_query2433 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0363 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 36 6 21 202 3 14 6 18 1 (-1)
    (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1711 ordered_query0423 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0258
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1201_0532 :
    rowColumnCheck integerGrams directData pair1201 532 = true :=
  row_decoded_column integerGrams directData pair1201 pair0532 532 pair_query0532.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1201 pair0532 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1201 pair0532 21 25 8 32 0 0 0 0 0 pair_query1201.permutations pair_query0532.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1201 pair0532 1201 532 236 3 7 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1201 pair_query0532 holo_map236 holo_dim3 holo_nums3 entry_holo3_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    8 32 25 2 1 15 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1415 ordered_query2169 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0632 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 32 8 25 238 3 15 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1439 ordered_query0561 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 8 32 21 238 3 8 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1683 ordered_query2165 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 32 8 21 2 1 22 5 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1707 ordered_query0557
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0885 (by decide +kernel) )) scalar065_10)

theorem coefficient_1201_0591 :
    rowColumnCheck integerGrams directData pair1201 591 = true :=
  row_decoded_column integerGrams directData pair1201 pair0591 591 pair_query0591.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1201 pair0591 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1201 pair0591 21 25 9 33 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1201.permutations
    pair_query0591.permutations (row_hnum_of_cached_queries integerGrams directData pair1201 pair0591 1201 591 236 3 7 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1201
    pair_query0591 holo_map236 holo_dim3 holo_nums3 entry_holo3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 9 33 25 10 2 12 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1416 ordered_query2236 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0363 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    33 9 25 230 3 15 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1440 ordered_query0628 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 9 33 21 230 3 9 16 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1684 ordered_query2232 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25
    33 9 21 10 2 22 3 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1708 ordered_query0624 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0619 (by decide +kernel) )) scalar056_02)

theorem coefficient_1201_0645 :
    rowColumnCheck integerGrams directData pair1201 645 = true :=
  row_decoded_column integerGrams directData pair1201 pair0645 645 pair_query0645.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1201 pair0645 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1201 pair0645 21 25 10 30 0 0 0 0 0 pair_query1201.permutations pair_query0645.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1201 pair0645 1201 645 236 3 7 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1201 pair_query0645 holo_map236 holo_dim3 holo_nums3 entry_holo3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    10 30 25 138 2 12 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1417 ordered_query2035 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0360 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 30 10 25 102 2 21 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1437 ordered_query0695 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0591 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 10 30 21 102 2 12 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1685 ordered_query2031 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0360 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 30 10 21 138 2 21 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1705
    ordered_query0691 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0591 (by decide +kernel) )) scalar065_10)

theorem coefficient_1201_0702 :
    rowColumnCheck integerGrams directData pair1201 702 = true :=
  row_decoded_column integerGrams directData pair1201 pair0702 702 pair_query0702.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1201 pair0702 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1201
    pair0702 21 25 11 31 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1201.permutations pair_query0702.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1201 pair0702 1201 702 236 3 7 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1201 pair_query0702
    holo_map236 holo_dim3 holo_nums3 entry_holo3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 11 31 25 130 2 12 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1418 ordered_query2102 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0363 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    31 11 25 110 3 15 4 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1438 ordered_query0762 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 11 31 21 110 3 9 16 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1686
    ordered_query2098 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 31 11 21 130 2 22 3 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1706 ordered_query0758 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0619
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1201_0867 :
    rowColumnCheck integerGrams directData pair1201 867 = true :=
  row_decoded_column integerGrams directData pair1201 pair0867 867 pair_query0867.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1201 pair0867 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1201 pair0867 21 25 14 34 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1201.permutations
    pair_query0867.permutations (row_hnum_of_cached_queries integerGrams directData pair1201 pair0867 1201 867 236 3 7 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1201
    pair_query0867 holo_map236 holo_dim3 holo_nums3 entry_holo3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 14 34 25 142 3 12 17 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1421 ordered_query2303 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    34 14 25 98 2 22 3 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1441 ordered_query0963 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0619 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 14 34 21 98 2 12 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1689
    ordered_query2299 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0363 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 34 14 21 142 3 14 6 18 1 1
    (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1709 ordered_query0959 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0258
    (by decide +kernel) )) scalar056_01)

theorem coefficient_1201_1063 :
    rowColumnCheck integerGrams directData pair1201 1063 = true :=
  row_decoded_column integerGrams directData pair1201 pair1063 1063 pair_query1063.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1201 pair1063 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1201
    pair1063 21 25 18 28 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1201.permutations pair_query1063.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1201 pair1063 1201 1063 236 3 7 8 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1201 pair_query1063
    holo_map236 holo_dim3 holo_nums3 entry_holo3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 18 28 25 204 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query1425 ordered_query1901 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    28 18 25 32 1 35 32 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1435 ordered_query1231 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1432 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 18 28 21 32 1 22 25 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1693 ordered_query1897 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0905 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 25 28 18 21 204 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1703 ordered_query1227 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0086 (by decide +kernel) )) scalar056_07)

theorem coefficient_1201_1201 :
    rowColumnCheck integerGrams directData pair1201 1201 = true :=
  row_decoded_column integerGrams directData pair1201 pair1201 1201 pair_query1201.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1201 pair1201 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1201
    pair1201 21 25 21 25 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1201.permutations pair_query1201.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1201 pair1201 1201 1201 236 3 7 7 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1201 pair_query1201 holo_map236
    holo_dim3 holo_nums3 entry_holo3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 25 25 0 0 21 25 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1428 ordered_query1700 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1432 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 25
    21 25 236 3 17 17 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1432 ordered_query1432 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 21 25 21 236 3 14 14 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1696
    ordered_query1696 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 25 21 21 0 0 25 21 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1700 ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1696 (by decide +kernel) )) scalar056_13)

theorem coefficient_1202_0230 :
    rowColumnCheck integerGrams directData pair1202 230 = true :=
  row_decoded_column integerGrams directData pair1202 pair0230 230 pair_query0230.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1202 pair0230 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1202 pair0230 21 26 3 35 0 0 0 0 0 pair_query1202.permutations pair_query0230.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1202 pair0230 1202 230 228 3 7 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1202 pair_query0230 holo_map228 holo_dim3 holo_nums3 entry_holo3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    3 35 26 198 3 11 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1410 ordered_query2371 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0215 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 35 3 26 34 1 25 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1442 ordered_query0227 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 3 35 21 34 1 13 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1745 ordered_query2366
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0555 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 35 3 21 198 3 14 0 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1777 ordered_query0222 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0252 (by decide +kernel) )) scalar065_10)

theorem coefficient_1202_0477 :
    rowColumnCheck integerGrams directData pair1202 477 = true :=
  row_decoded_column integerGrams directData pair1202 pair0477 477 pair_query0477.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1202 pair0477 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1202
    pair0477 21 26 7 36 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1202.permutations pair_query0477.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1202 pair0477 1202 477 228 3 7 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1202 pair_query0477
    holo_map228 holo_dim3 holo_nums3 entry_holo3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 7 36 26 194 3 12 17 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query1414 ordered_query2438 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    36 7 26 38 2 22 4 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1443 ordered_query0495 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0620 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 7 36 21 38 2 13 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1749
    ordered_query2433 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0391 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 36 7 21 194 3 14 6 18 1 (-1)
    (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1778 ordered_query0490 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0258
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1202_0533 :
    rowColumnCheck integerGrams directData pair1202 533 = true :=
  row_decoded_column integerGrams directData pair1202 pair0533 533 pair_query0533.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1202 pair0533 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1202 pair0533 21 26 8 33 0 0 0 0 0 pair_query1202.permutations pair_query0533.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1202 pair0533 1202 533 228 3 7 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1202 pair_query0533 holo_map228 holo_dim3 holo_nums3 entry_holo3_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    8 33 26 2 1 15 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1415 ordered_query2237 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0633 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 33 8 26 230 3 15 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1440 ordered_query0562 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 8 33 21 230 3 8 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1750 ordered_query2232 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 33 8 21 2 1 23 5 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1775 ordered_query0557
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0925 (by decide +kernel) )) scalar065_10)

theorem coefficient_1202_0590 :
    rowColumnCheck integerGrams directData pair1202 590 = true :=
  row_decoded_column integerGrams directData pair1202 pair0590 590 pair_query0590.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1202 pair0590 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1202
    pair0590 21 26 9 32 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1202.permutations pair_query0590.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1202 pair0590 1202 590 228 3 7 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1202 pair_query0590
    holo_map228 holo_dim3 holo_nums3 entry_holo3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 9 32 26 10 2 12 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1416 ordered_query2170 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0362 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 32 9 26 238 3 15 3 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1439 ordered_query0629 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0273
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 9 32 21 238 3 10 16 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1751 ordered_query2165
    mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 32 9 21 10 2 23 3 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1774 ordered_query0624 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0647 (by decide +kernel) )) scalar056_06)

theorem coefficient_1202_0646 :
    rowColumnCheck integerGrams directData pair1202 646 = true :=
  row_decoded_column integerGrams directData pair1202 pair0646 646 pair_query0646.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1202 pair0646 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1202 pair0646 21 26 10 31 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1202.permutations
    pair_query0646.permutations (row_hnum_of_cached_queries integerGrams directData pair1202 pair0646 1202 646 228 3 7 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1202
    pair_query0646 holo_map228 holo_dim3 holo_nums3 entry_holo3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 10 31 26 138 2 12 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1417 ordered_query2103 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0362 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    31 10 26 110 3 15 3 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1438 ordered_query0696 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 10 31 21 110 3 10 16 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1752
    ordered_query2098 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 31 10 21 138 2 23 3 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1773 ordered_query0691 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0647
    (by decide +kernel) )) scalar056_02)

theorem coefficient_1202_0701 :
    rowColumnCheck integerGrams directData pair1202 701 = true :=
  row_decoded_column integerGrams directData pair1202 pair0701 701 pair_query0701.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1202 pair0701 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1202 pair0701 21 26 11 30 0 0 0 0 0 pair_query1202.permutations pair_query0701.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1202 pair0701 1202 701 228 3 7 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1202 pair_query0701 holo_map228 holo_dim3 holo_nums3 entry_holo3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    11 30 26 130 2 12 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1418 ordered_query2036 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0360 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 30 11 26 102 2 21 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1437 ordered_query0763 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0592 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 11 30 21 102 2 13 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1753 ordered_query2031 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0388 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 30 11 21 130 2 21 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1772
    ordered_query0758 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0591 (by decide +kernel) )) scalar065_10)

theorem coefficient_1202_0919 :
    rowColumnCheck integerGrams directData pair1202 919 = true :=
  row_decoded_column integerGrams directData pair1202 pair0919 919 pair_query0919.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1202 pair0919 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1202 pair0919 21 26 15 34 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1202.permutations
    pair_query0919.permutations (row_hnum_of_cached_queries integerGrams directData pair1202 pair0919 1202 919 228 3 7 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1202
    pair_query0919 holo_map228 holo_dim3 holo_nums3 entry_holo3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 15 34 26 134 3 12 17 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1422 ordered_query2304 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    34 15 26 98 2 22 4 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1441 ordered_query1031 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0620 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 15 34 21 98 2 13 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1757
    ordered_query2299 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0391 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 34 15 21 134 3 14 6 18 1 1
    (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1776 ordered_query1026 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0258
    (by decide +kernel) )) scalar056_01)

theorem coefficient_1202_1111 :
    rowColumnCheck integerGrams directData pair1202 1111 = true :=
  row_decoded_column integerGrams directData pair1202 pair1111 1111 pair_query1111.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1202 pair1111 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1202
    pair1111 21 26 19 28 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1202.permutations pair_query1111.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1202 pair1111 1202 1111 228 3 7 8 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1202 pair_query1111
    holo_map228 holo_dim3 holo_nums3 entry_holo3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 19 28 26 196 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query1426 ordered_query1902 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    28 19 26 32 1 35 33 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1435 ordered_query1299 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1433 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 19 28 21 32 1 23 25 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1761 ordered_query1897 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0945 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 26 28 19 21 196 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1770 ordered_query1294 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0086 (by decide +kernel) )) scalar056_07)

theorem coefficient_1202_1202 :
    rowColumnCheck integerGrams directData pair1202 1202 = true :=
  row_decoded_column integerGrams directData pair1202 pair1202 1202 pair_query1202.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1202 pair1202 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1202
    pair1202 21 26 21 26 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1202.permutations pair_query1202.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1202 pair1202 1202 1202 228 3 7 7 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1202 pair_query1202 holo_map228
    holo_dim3 holo_nums3 entry_holo3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 26 26 0 0 21 26 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1428 ordered_query1768 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1433 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 26
    21 26 228 3 17 17 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1433 ordered_query1433 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 21 26 21 228 3 14 14 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1763
    ordered_query1763 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 26 21 21 0 0 26 21 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1768 ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1763 (by decide +kernel) )) scalar056_13)

theorem coefficient_1203_0036 :
    rowColumnCheck integerGrams directData pair1203 36 = true :=
  row_decoded_column integerGrams directData pair1203 pair0036 36 pair_query0036.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair0036 23865452385123749400000000000 0 4 ((-43959003320686355992444273920) +
    ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1203 pair0036 21 27 0 36 (-43959003320686355992444273920) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) pair_query1203.permutations
    pair_query0036.permutations (row_hnum_of_cached_queries integerGrams directData pair1203 pair0036 1203 36 96 2 13 0 14 1 1 (-43959003320686355992444273920) (-43959003320686355992444273920) _ _ IntegerQuarticData.holo2 pair_query1203
    pair_query0036 holo_map096 holo_dim2 holo_nums2 entry_holo2_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 0 36 27 70 2 17 27 28 1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query1407 ordered_query2439 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0503 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    36 0 27 38 2 22 0 28 (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query1443 ordered_query0027 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0616 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 0 36 21 38 2 17 27 28 1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query1809
    ordered_query2433 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0503 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 36 0 21 70 2 22 0 28 (-1) 1
    12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query1845 ordered_query0021 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0616
    (by decide +kernel) )) scalar056_10)

theorem coefficient_1203_0293 :
    rowColumnCheck integerGrams directData pair1203 293 = true :=
  row_decoded_column integerGrams directData pair1203 pair0293 293 pair_query0293.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair0293 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1203 pair0293 21 27 4 35 0 0 0 0 0 pair_query1203.permutations pair_query0293.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1203 pair0293 1203 293 96 2 13 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1203 pair_query0293 holo_map096 holo_dim2 holo_nums2 entry_holo2_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    4 35 27 66 2 18 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1411 ordered_query2372 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0530 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 35 4 27 34 1 25 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1442 ordered_query0295 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 4 35 21 34 1 14 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1813 ordered_query2366
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0595 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 35 4 21 66 2 23 9 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1844 ordered_query0289 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0653 (by decide +kernel) )) scalar065_10)

theorem coefficient_1203_0534 :
    rowColumnCheck integerGrams directData pair1203 534 = true :=
  row_decoded_column integerGrams directData pair1203 pair0534 534 pair_query0534.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair0534 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1203 pair0534 21 27 8 34 0 0 0 0 0 pair_query1203.permutations pair_query0534.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1203 pair0534 1203 534 96 2 13 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1203 pair_query0534 holo_map096 holo_dim2 holo_nums2 entry_holo2_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    8 34 27 2 1 15 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1415 ordered_query2305 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0634 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 34 8 27 98 2 22 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1441 ordered_query0563 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0624 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 8 34 21 98 2 19 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1817 ordered_query2299 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0559 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 34 8 21 2 1 24 5 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1843 ordered_query0557
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0965 (by decide +kernel) )) scalar065_10)

theorem coefficient_1203_0756 :
    rowColumnCheck integerGrams directData pair1203 756 = true :=
  row_decoded_column integerGrams directData pair1203 pair0756 756 pair_query0756.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair0756 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1203
    pair0756 21 27 12 30 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query1203.permutations pair_query0756.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1203 pair0756 1203 756 96 2 13 1 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query1203 pair_query0756 holo_map096
    holo_dim2 holo_nums2 entry_holo2_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 12 30 27 6 2 18 24 28 1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query1419 ordered_query2037 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 30 12 27 102 2 21 9 28
    (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1437 ordered_query0831 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0597
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 12 30 21 102 2 18 24 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1821 ordered_query2031
    mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 30 12 21 6 2 21 9 28 1 1 36054716399599463140659507423
    36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1839 ordered_query0825 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0597 (by decide +kernel) )) scalar056_00)

theorem coefficient_1203_0811 :
    rowColumnCheck integerGrams directData pair1203 811 = true :=
  row_decoded_column integerGrams directData pair1203 pair0811 811 pair_query0811.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair0811 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1203
    pair0811 21 27 13 31 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1203.permutations pair_query0811.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1203 pair0811 1203 811 96 2 13 2 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1203 pair_query0811 holo_map096 holo_dim2
    holo_nums2 entry_holo2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 13 31 27 14 3 12 16 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1420
    ordered_query2104 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 31 13 27 110 3 15 6 18 (-1) (-1)
    11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1438 ordered_query0898 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0276
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 13 31 21 110 3 12 16 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1822 ordered_query2098
    mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 31 13 21 14 3 15 6 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1840 ordered_query0892 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0276 (by decide +kernel) )) scalar063_01)

theorem coefficient_1203_0865 :
    rowColumnCheck integerGrams directData pair1203 865 = true :=
  row_decoded_column integerGrams directData pair1203 pair0865 865 pair_query0865.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair0865 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1203
    pair0865 21 27 14 32 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1203.permutations pair_query0865.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1203 pair0865 1203 865 96 2 13 3 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1203 pair_query0865 holo_map096 holo_dim2
    holo_nums2 entry_holo2_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 14 32 27 142 3 12 16 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1421
    ordered_query2171 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 32 14 27 238 3 15 6 18 (-1) (-1)
    11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1439 ordered_query0965 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0276
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 14 32 21 238 3 12 16 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1823 ordered_query2165
    mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 32 14 21 142 3 15 6 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1841 ordered_query0959 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0276 (by decide +kernel) )) scalar063_01)

theorem coefficient_1203_0918 :
    rowColumnCheck integerGrams directData pair1203 918 = true :=
  row_decoded_column integerGrams directData pair1203 pair0918 918 pair_query0918.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair0918 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1203
    pair0918 21 27 15 33 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1203.permutations pair_query0918.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1203 pair0918 1203 918 96 2 13 4 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1203 pair_query0918 holo_map096 holo_dim2
    holo_nums2 entry_holo2_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 15 33 27 134 3 12 16 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1422
    ordered_query2238 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 33 15 27 230 3 15 6 18 (-1) (-1)
    11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1440 ordered_query1032 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0276
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 15 33 21 230 3 12 16 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1824 ordered_query2232
    mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 33 15 21 134 3 15 6 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1842 ordered_query1026 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0276 (by decide +kernel) )) scalar063_01)

theorem coefficient_1203_0965 :
    rowColumnCheck integerGrams directData pair1203 965 = true :=
  row_decoded_column integerGrams directData pair1203 pair0965 965 pair_query0965.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair0965 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1203 pair0965 21 27 16 29 0 0 0 0 0 pair_query1203.permutations pair_query0965.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1203 pair0965 1203 965 96 2 13 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1203 pair_query0965 holo_map096 holo_dim2 holo_nums2 entry_holo2_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    21 16 29 27 68 1 14 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1423 ordered_query1970 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0595 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 29 16 27 36 2 26 24 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1436 ordered_query1099 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0752 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 16 29 21 36 2 21 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1825 ordered_query1964
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0611 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 29 16 21 68 1 25 4 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query1838 ordered_query1093 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1004 (by decide +kernel) )) scalar065_10)

theorem coefficient_1203_1158 :
    rowColumnCheck integerGrams directData pair1203 1158 = true :=
  row_decoded_column integerGrams directData pair1203 pair1158 1158 pair_query1158.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair1158 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1203 pair1158 21 27 20 28 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query1203.permutations
    pair_query1158.permutations (row_hnum_of_cached_queries integerGrams directData pair1203 pair1158 1203 1158 96 2 13 12 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query1203
    pair_query1158 holo_map096 holo_dim2 holo_nums2 entry_holo2_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 20 28 27 64 1 24 25 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1427 ordered_query1903 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0985 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 28 20 27 32 1 35 34 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1435 ordered_query1367
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1434 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 20 28 21 32 1 24 25 40 (-1) (-1)
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1829 ordered_query1897 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0985 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 28 20 21 64 1 35 34 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1837
    ordered_query1361 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1434 (by decide +kernel) )) scalar056_11)

theorem coefficient_1203_1203 :
    rowColumnCheck integerGrams directData pair1203 1203 = true :=
  row_decoded_column integerGrams directData pair1203 pair1203 1203 pair_query1203.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair1203 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1203
    pair1203 21 27 21 27 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query1203.permutations pair_query1203.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1203 pair1203 1203 1203 96 2 13 13 14 1 1 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query1203 pair_query1203 holo_map096
    holo_dim2 holo_nums2 entry_holo2_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 27 27 0 0 21 27 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query1428 ordered_query1836 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1434 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 27
    21 27 96 2 26 26 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query1434 ordered_query1434 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0754 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 21 27 21 96 2 23 23 28 1 1 90690343455123246571199673210 90690343455123246571199673210
    IntegerQuarticData.mixed2 ordered_query1830 ordered_query1830 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0667 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 27 27 21 21 0 0 27 21 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query1836 ordered_query1428 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1830 (by decide +kernel) )) scalar056_15)

theorem coefficient_1203_1244 :
    rowColumnCheck integerGrams directData pair1203 1244 = true :=
  row_decoded_column integerGrams directData pair1203 pair1244 1244 pair_query1244.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair1244 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1203 pair1244 21 27 22 23 0 0 0 0 0 pair_query1203.permutations pair_query1244.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1203 pair1244 1203 1244 96 2 13 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1203 pair_query1244 holo_map096 holo_dim2 holo_nums2 entry_holo2_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    21 22 23 27 4 1 24 5 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1429 ordered_query1568 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0965 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 23 22 27 100 2 25 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1430 ordered_query1501 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0727 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 22 23 21 100 2 22 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1831 ordered_query1562
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0636 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 23 22 21 4 1 15 34 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query1832 ordered_query1495 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0634 (by decide +kernel) )) scalar065_10)

theorem coefficient_1203_1981 :
    rowColumnCheck integerGrams directData pair1203 1981 = true :=
  row_decoded_column integerGrams directData pair1203 pair1981 1981 pair_query1981.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair1981 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1203
    pair1981 21 27 43 46 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1203.permutations pair_query1981.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1203 pair1981 1203 1981 96 2 13 5 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1203 pair_query1981 holo_map096
    holo_dim2 holo_nums2 entry_holo2_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 43 46 27 7 3 3 13 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1450 ordered_query3109 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 46 43 27 103 3 5 10 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1453 ordered_query2908 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 43 46 21 103 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1852 ordered_query3103
    mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 46 43 21 7 3 5 10 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1855 ordered_query2902 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100 (by decide +kernel) )) scalar063_01)

theorem coefficient_1203_2176 :
    rowColumnCheck integerGrams directData pair1203 2176 = true :=
  row_decoded_column integerGrams directData pair1203 pair2176 2176 pair_query2176.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair2176 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1203
    pair2176 21 27 53 56 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1203.permutations pair_query2176.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1203 pair2176 1203 2176 96 2 13 6 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1203 pair_query2176 holo_map096
    holo_dim2 holo_nums2 entry_holo2_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 53 56 27 23 3 3 13 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1460 ordered_query3779 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 56 53 27 119 3 5 10 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1463 ordered_query3578 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 53 56 21 119 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1862 ordered_query3773
    mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 56 53 21 23 3 5 10 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1865 ordered_query3572 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100 (by decide +kernel) )) scalar063_01)

theorem coefficient_1203_2271 :
    rowColumnCheck integerGrams directData pair1203 2271 = true :=
  row_decoded_column integerGrams directData pair1203 pair2271 2271 pair_query2271.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair2271 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1203
    pair2271 21 27 63 66 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1203.permutations pair_query2271.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1203 pair2271 1203 2271 96 2 13 7 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1203 pair_query2271 holo_map096
    holo_dim2 holo_nums2 entry_holo2_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 63 66 27 22 3 3 13 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1470 ordered_query4449 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 66
    63 27 118 3 5 10 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1473 ordered_query4248 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 63 66 21 118 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920
    IntegerQuarticData.mixed3 ordered_query1872 ordered_query4443 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 27 66 63 21 22 3 5 10 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1875 ordered_query4242 First066Data.first066_mixed_map022
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100 (by decide +kernel) )) scalar063_01)

theorem coefficient_1204_0030 :
    rowColumnCheck integerGrams directData pair1204 30 = true :=
  row_decoded_column integerGrams directData pair1204 pair0030 30 pair_query0030.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair0030 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1204 pair0030 21 28 0 30 0 0 0 0 0 pair_query1204.permutations pair_query0030.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1204 pair0030 1204 30 32 1 15 0 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1204 pair_query0030 holo_map032 holo_dim1 holo_nums1 entry_holo1_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    0 30 28 70 2 17 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1407 ordered_query2038 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0500 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 30 0 28 102 2 21 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1437 ordered_query0028 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0588 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 0 30 21 102 2 17 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1876 ordered_query2031 mixed_map102 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0500 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 30 0 21 70 2 21 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1906 ordered_query0021 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0588 (by decide +kernel) )) scalar065_10)

theorem coefficient_1204_0097 :
    rowColumnCheck integerGrams directData pair1204 97 = true :=
  row_decoded_column integerGrams directData pair1204 pair0097 97 pair_query0097.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair0097 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1204 pair0097 21 28 1 31 0 0 0 0 0 pair_query1204.permutations pair_query0097.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1204 pair0097 1204 97 32 1 15 1 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1204 pair_query0097 holo_map032 holo_dim1 holo_nums1 entry_holo1_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    1 31 28 78 3 11 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1408 ordered_query2105 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 31 1 28 110 3 15 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1438 ordered_query0095 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 1 31 21 110 3 11 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1877 ordered_query2098 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 31 1 21 78 3 15 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1907 ordered_query0088 mixed_map078
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0270 (by decide +kernel) )) scalar065_10)

theorem coefficient_1204_0163 :
    rowColumnCheck integerGrams directData pair1204 163 = true :=
  row_decoded_column integerGrams directData pair1204 pair0163 163 pair_query0163.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair0163 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1204 pair0163 21 28 2 32 0 0 0 0 0 pair_query1204.permutations pair_query0163.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1204 pair0163 1204 163 32 1 15 2 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1204 pair_query0163 holo_map032 holo_dim1 holo_nums1 entry_holo1_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    2 32 28 206 3 11 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1409 ordered_query2172 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 32 2 28 238 3 15 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1439 ordered_query0162 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 2 32 21 238 3 11 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1878 ordered_query2165 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 32 2 21 206 3 15 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1908 ordered_query0155 mixed_map206
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0270 (by decide +kernel) )) scalar065_10)

theorem coefficient_1204_0228 :
    rowColumnCheck integerGrams directData pair1204 228 = true :=
  row_decoded_column integerGrams directData pair1204 pair0228 228 pair_query0228.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair0228 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1204 pair0228 21 28 3 33 0 0 0 0 0 pair_query1204.permutations pair_query0228.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1204 pair0228 1204 228 32 1 15 3 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1204 pair_query0228 holo_map032 holo_dim1 holo_nums1 entry_holo1_0303 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    3 33 28 198 3 11 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1410 ordered_query2239 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 33 3 28 230 3 15 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1440 ordered_query0229 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 3 33 21 230 3 11 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1879 ordered_query2232 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 33 3 21 198 3 15 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1909 ordered_query0222 mixed_map198
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0270 (by decide +kernel) )) scalar065_10)

theorem coefficient_1204_0292 :
    rowColumnCheck integerGrams directData pair1204 292 = true :=
  row_decoded_column integerGrams directData pair1204 pair0292 292 pair_query0292.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair0292 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1204 pair0292 21 28 4 34 0 0 0 0 0 pair_query1204.permutations pair_query0292.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1204 pair0292 1204 292 32 1 15 4 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1204 pair_query0292 holo_map032 holo_dim1 holo_nums1 entry_holo1_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    4 34 28 66 2 18 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1411 ordered_query2306 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0531 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 34 4 28 98 2 22 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1441 ordered_query0296 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0625 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 4 34 21 98 2 18 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1880 ordered_query2299 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0531 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 34 4 21 66 2 22 9 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1910 ordered_query0289
    mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0625 (by decide +kernel) )) scalar065_10)

theorem coefficient_1204_0535 :
    rowColumnCheck integerGrams directData pair1204 535 = true :=
  row_decoded_column integerGrams directData pair1204 pair0535 535 pair_query0535.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair0535 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1204 pair0535 21 28 8 35 0 0 0 0 0 pair_query1204.permutations pair_query0535.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1204 pair0535 1204 535 32 1 15 5 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1204 pair_query0535 holo_map032 holo_dim1 holo_nums1 entry_holo1_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    8 35 28 2 1 15 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1415 ordered_query2373 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0635 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 35 8 28 34 1 25 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1442 ordered_query0564 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 8 35 21 34 1 15 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1884 ordered_query2366
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0635 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 35 8 21 2 1 25 5 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query1911 ordered_query0557 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1005 (by decide +kernel) )) scalar065_10)

theorem coefficient_1204_0762 :
    rowColumnCheck integerGrams directData pair1204 762 = true :=
  row_decoded_column integerGrams directData pair1204 pair0762 762 pair_query0762.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair0762 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1204 pair0762 21 28 12 36 0 0 0 0 0 pair_query1204.permutations pair_query0762.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1204 pair0762 1204 762 32 1 15 6 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1204 pair_query0762 holo_map032 holo_dim1 holo_nums1 entry_holo1_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    12 36 28 6 2 18 27 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1419 ordered_query2440 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0531 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 36 12 28 38 2 22 9 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1443 ordered_query0832 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0625 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 12 36 21 38 2 18 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1888 ordered_query2433 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0531 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 36 12 21 6 2 22 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1912 ordered_query0825 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0625 (by decide +kernel) )) scalar065_10)

theorem coefficient_1204_0959 :
    rowColumnCheck integerGrams directData pair1204 959 = true :=
  row_decoded_column integerGrams directData pair1204 pair0959 959 pair_query0959.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair0959 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1204 pair0959 21 28 16 23 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query1204.permutations
    pair_query0959.permutations (row_hnum_of_cached_queries integerGrams directData pair1204 pair0959 1204 959 32 1 15 10 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query1204 pair_query0959 holo_map032 holo_dim1 holo_nums1 entry_holo1_0310 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 16 23 28 68 1 14 5 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query1423 ordered_query1569 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0565 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 23 16 28 100 2 25 24 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query1430 ordered_query1100
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0724 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 16 23 21 100 2 21 20 28 (-1) (-1)
    (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query1892 ordered_query1562 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0608 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 23 16 21 68 1 15 4 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query1899
    ordered_query1093 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0604 (by decide +kernel) )) scalar065_11)

theorem coefficient_1204_1010 :
    rowColumnCheck integerGrams directData pair1204 1010 = true :=
  row_decoded_column integerGrams directData pair1204 pair1010 1010 pair_query1010.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair1010 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1204 pair1010 21 28 17 24 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1204.permutations
    pair_query1010.permutations (row_hnum_of_cached_queries integerGrams directData pair1204 pair1010 1204 1010 32 1 15 11 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1204 pair_query1010 holo_map032 holo_dim1 holo_nums1 entry_holo1_0311 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 17 24 28 76 2 11 3 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1424 ordered_query1636 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0311 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 24 17 28 108 3 17 16 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1431 ordered_query1167 mixed_map108
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 17 24 21 108 3 15 14 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1893 ordered_query1629 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0284 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 24 17 21 76 2 12 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1900 ordered_query1160 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0338 (by decide +kernel) )) scalar065_12)

theorem coefficient_1204_1060 :
    rowColumnCheck integerGrams directData pair1204 1060 = true :=
  row_decoded_column integerGrams directData pair1204 pair1060 1060 pair_query1060.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair1060 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1204 pair1060 21 28 18 25 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1204.permutations
    pair_query1060.permutations (row_hnum_of_cached_queries integerGrams directData pair1204 pair1060 1204 1060 32 1 15 12 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1204 pair_query1060 holo_map032 holo_dim1 holo_nums1 entry_holo1_0312 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 18 25 28 204 2 11 3 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1425 ordered_query1703 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0311 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 25 18 28 236 3 17 16 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1432 ordered_query1234 mixed_map236
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 18 25 21 236 3 15 14 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1894 ordered_query1696 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0284 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 25 18 21 204 2 12 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1901 ordered_query1227 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0338 (by decide +kernel) )) scalar065_12)

theorem coefficient_1204_1109 :
    rowColumnCheck integerGrams directData pair1204 1109 = true :=
  row_decoded_column integerGrams directData pair1204 pair1109 1109 pair_query1109.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair1109 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1204 pair1109 21 28 19 26 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1204.permutations
    pair_query1109.permutations (row_hnum_of_cached_queries integerGrams directData pair1204 pair1109 1204 1109 32 1 15 13 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1204 pair_query1109 holo_map032 holo_dim1 holo_nums1 entry_holo1_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 19 26 28 196 2 11 3 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1426 ordered_query1770 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0311 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 26 19 28 228 3 17 16 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1433 ordered_query1301 mixed_map228
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 19 26 21 228 3 15 14 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1895 ordered_query1763 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0284 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 26 19 21 196 2 12 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1902 ordered_query1294 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0338 (by decide +kernel) )) scalar065_12)

theorem coefficient_1204_1157 :
    rowColumnCheck integerGrams directData pair1204 1157 = true :=
  row_decoded_column integerGrams directData pair1204 pair1157 1157 pair_query1157.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair1157 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1204 pair1157 21 28 20 27 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1204.permutations
    pair_query1157.permutations (row_hnum_of_cached_queries integerGrams directData pair1204 pair1157 1204 1157 32 1 15 14 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1204
    pair_query1157 holo_map032 holo_dim1 holo_nums1 entry_holo1_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 20 27 28 64 1 24 35 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1427 ordered_query1837 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0995 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    27 20 28 96 2 26 27 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1434 ordered_query1368 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0755 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 20 27 21 96 2 22 23 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query1896 ordered_query1830 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0639 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 28 27 20 21 64 1 25 34 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query1903 ordered_query1361 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1034 (by decide +kernel) )) scalar065_13)

theorem coefficient_1204_1204 :
    rowColumnCheck integerGrams directData pair1204 1204 = true :=
  row_decoded_column integerGrams directData pair1204 pair1204 1204 pair_query1204.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair1204 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1204
    pair1204 21 28 21 28 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query1204.permutations pair_query1204.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1204 pair1204 1204 1204 32 1 15 15 20 (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query1204 pair_query1204 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 28 28 0 0 21 28 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query1428 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1435 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 28
    21 28 32 1 35 35 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query1435 ordered_query1435 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1435 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 21 28 21 32 1 25 25 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080
    IntegerQuarticData.mixed1 ordered_query1897 ordered_query1897 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1025 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 28 28 21 21 0 0 28 21 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query1904 ordered_query1428 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1897 (by decide +kernel) )) scalar065_14)

theorem coefficient_1204_1250 :
    rowColumnCheck integerGrams directData pair1204 1250 = true :=
  row_decoded_column integerGrams directData pair1204 pair1250 1250 pair_query1250.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair1250 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1204 pair1250 21 28 22 29 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1204.permutations
    pair_query1250.permutations (row_hnum_of_cached_queries integerGrams directData pair1204 pair1250 1204 1250 32 1 15 16 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1204
    pair_query1250 holo_map032 holo_dim1 holo_nums1 entry_holo1_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 22 29 28 4 1 24 35 40 1 1 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1429 ordered_query1971 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0995 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    29 22 28 36 2 26 27 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1436 ordered_query1502 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0755 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 22 29 21 36 2 22 23 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query1898 ordered_query1964 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0639 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 28 29 22 21 4 1 25 34 40 1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query1905 ordered_query1495 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1034 (by decide +kernel) )) scalar065_13)

theorem coefficient_1204_1822 :
    rowColumnCheck integerGrams directData pair1204 1822 = true :=
  row_decoded_column integerGrams directData pair1204 pair1822 1822 pair_query1822.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair1822 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1204 pair1822 21 28 37 46 0 0 0 0 0 pair_query1204.permutations pair_query1822.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1204 pair1822 1204 1822 32 1 15 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1204 pair_query1822 holo_map032 holo_dim1 holo_nums1 entry_holo1_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    21 37 46 28 71 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1444 ordered_query3110 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 46 37 28 103 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1453 ordered_query2507 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 37 46 21 103 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1913 ordered_query3103 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 46 37 21 71 3 5 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1922 ordered_query2500 mixed_map071
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_1204_2003 :
    rowColumnCheck integerGrams directData pair1204 2003 = true :=
  row_decoded_column integerGrams directData pair1204 pair2003 2003 pair_query2003.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair2003 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1204 pair2003 21 28 44 45 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1204.permutations
    pair_query2003.permutations (row_hnum_of_cached_queries integerGrams directData pair1204 pair2003 1204 2003 32 1 15 17 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1204 pair_query2003 holo_map032 holo_dim1 holo_nums1 entry_holo1_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 44 45 28 69 2 5 15 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1451 ordered_query3043 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0155 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 45 44 28 101 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1452 ordered_query2976
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 44 45 21 101 3 5 12 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1920 ordered_query3036 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 45 44 21 69 2 6 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1921
    ordered_query2969 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0182 (by decide +kernel) )) scalar065_12)

theorem coefficient_1204_2077 :
    rowColumnCheck integerGrams directData pair1204 2077 = true :=
  row_decoded_column integerGrams directData pair1204 pair2077 2077 pair_query2077.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair2077 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1204 pair2077 21 28 47 56 0 0 0 0 0 pair_query1204.permutations pair_query2077.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1204 pair2077 1204 2077 32 1 15 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1204 pair_query2077 holo_map032 holo_dim1 holo_nums1 entry_holo1_0308 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    21 47 56 28 87 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1454 ordered_query3780 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 56 47 28 119 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1463 ordered_query3177 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 47 56 21 119 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1923 ordered_query3773 mixed_map119 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 56 47 21 87 3 5 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1932 ordered_query3170 mixed_map087
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_1204_2188 :
    rowColumnCheck integerGrams directData pair1204 2188 = true :=
  row_decoded_column integerGrams directData pair1204 pair2188 2188 pair_query2188.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair2188 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1204 pair2188 21 28 54 55 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1204.permutations
    pair_query2188.permutations (row_hnum_of_cached_queries integerGrams directData pair1204 pair2188 1204 2188 32 1 15 18 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1204 pair_query2188 holo_map032 holo_dim1 holo_nums1 entry_holo1_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 54 55 28 85 2 5 15 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1461 ordered_query3713 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0155 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 55 54 28 117 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1462 ordered_query3646
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 54 55 21 117 3 5 12 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1930 ordered_query3706 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 55 54 21 85 2 6 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1931
    ordered_query3639 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0182 (by decide +kernel) )) scalar065_12)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
