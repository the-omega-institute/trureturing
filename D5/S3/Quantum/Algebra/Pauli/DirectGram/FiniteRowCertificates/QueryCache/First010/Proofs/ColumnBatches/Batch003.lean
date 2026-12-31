/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First010/Proofs/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First010/Proofs/ColumnBatches/Batch003.coefficient_0638_0638
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0638_0638 :
    rowColumnCheck integerGrams directData pair0638 638 = true :=
  row_decoded_column integerGrams directData pair0638 pair0638 638 pair_query0638.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0638 pair0638 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0638 pair0638 10 23 10 23 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0638.permutations
    pair_query0638.permutations (row_hnum_of_cached_queries integerGrams directData pair0638 pair0638 638 638 238 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0638
    pair_query0638 holo_map238 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 23 23 0 0 10 23 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0680 ordered_query1564 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0693 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 10 23 10 23 238 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0693 ordered_query0693 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 10 23 10 238 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query1551 ordered_query1551 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23
    23 10 10 0 0 23 10 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1564 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1551 (by decide +kernel) )) scalar036_03)

theorem coefficient_0638_0695 :
    rowColumnCheck integerGrams directData pair0638 695 = true :=
  row_decoded_column integerGrams directData pair0638 pair0695 695 pair_query0695.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0638 pair0695 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0638 pair0695 10 23 11 24 0 0 0 0 0 pair_query0638.permutations pair_query0695.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0638 pair0695 638 695 238 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0638 pair_query0695 holo_map238 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    11 24 23 8 1 22 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0681 ordered_query1631 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0895 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 24 11 23 230 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0694 ordered_query0760 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 11 24 10 230 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1552 ordered_query1618 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 24 11 10 8 1 5 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1565 ordered_query0747 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0232 (by decide +kernel) )) scalar065_10)

theorem coefficient_0638_0860 :
    rowColumnCheck integerGrams directData pair0638 860 = true :=
  row_decoded_column integerGrams directData pair0638 pair0860 860 pair_query0860.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0638 pair0860 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0638 pair0860 10 23 14 27 0 0 0 0 0 pair_query0638.permutations pair_query0860.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0638 pair0860 638 860 238 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0638 pair_query0860 holo_map238 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    14 27 23 4 1 22 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0684 ordered_query1832 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0895 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 27 14 23 234 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0697 ordered_query0961 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 14 27 10 234 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1555 ordered_query1819 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 27 14 10 4 1 5 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1568 ordered_query0948 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0232 (by decide +kernel) )) scalar065_10)

theorem coefficient_0638_1070 :
    rowColumnCheck integerGrams directData pair0638 1070 = true :=
  row_decoded_column integerGrams directData pair0638 pair1070 1070 pair_query1070.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0638 pair1070 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0638 pair1070 10 23 18 35 0 0 0 0 0 pair_query0638.permutations pair_query1070.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0638 pair1070 638 1070 238 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0638 pair_query1070 holo_map238 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    18 35 23 70 2 3 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0688 ordered_query2368 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 35 18 23 168 2 3 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0705 ordered_query1229 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 18 35 10 168 2 20 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1559 ordered_query2355
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 35 18 10 70 2 20 12 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1576 ordered_query1216 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) )) scalar065_10)

theorem coefficient_0638_1208 :
    rowColumnCheck integerGrams directData pair0638 1208 = true :=
  row_decoded_column integerGrams directData pair0638 pair1208 1208 pair_query1208.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0638 pair1208 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0638 pair1208 10 23 21 32 0 0 0 0 0 pair_query0638.permutations pair_query1208.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0638 pair1208 638 1208 238 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0638 pair_query1208 holo_map238 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    21 32 23 138 2 3 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0691 ordered_query2167 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 32 21 23 100 2 3 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0702 ordered_query1430 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 21 32 10 100 2 20 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1562 ordered_query2154
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 32 21 10 138 2 20 12 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1573 ordered_query1417 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) )) scalar065_10)

theorem coefficient_0639_0223 :
    rowColumnCheck integerGrams directData pair0639 223 = true :=
  row_decoded_column integerGrams directData pair0639 pair0223 223 pair_query0223.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0639 pair0223 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0639 pair0223 10 24 3 28 0 0 0 0 0 pair_query0639.permutations pair_query0223.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0639 pair0223 639 223 230 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0639 pair_query0223 holo_map230 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 3
    28 24 76 2 18 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0673 ordered_query1900 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 28 3 24 170 2 3 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0698 ordered_query0225 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 3 28 10 170 2 18 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1611 ordered_query1886 mixed_map170 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 28 3 10 76 2 3 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1636 ordered_query0211 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0093 (by decide +kernel) )) scalar065_10)

theorem coefficient_0639_0470 :
    rowColumnCheck integerGrams directData pair0639 470 = true :=
  row_decoded_column integerGrams directData pair0639 pair0470 470 pair_query0470.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0639 pair0470 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0639
    pair0470 10 24 7 29 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0639.permutations pair_query0470.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0639 pair0470 639 470 230 3 3 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0639 pair_query0470
    holo_map230 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 7 29 24 72 2 22 12 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0677 ordered_query1967 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0628 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    29 7 24 174 3 5 4 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0699 ordered_query0493 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 7 29 10 174 3 9 13 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1615
    ordered_query1953 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 29 7 10 72 2 3 27 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1637 ordered_query0479 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0111
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0639_0526 :
    rowColumnCheck integerGrams directData pair0639 526 = true :=
  row_decoded_column integerGrams directData pair0639 pair0526 526 pair_query0526.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0639 pair0526 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0639 pair0526 10 24 8 26 0 0 0 0 0 pair_query0639.permutations pair_query0526.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0639 pair0526 639 526 230 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0639 pair_query0526 holo_map230 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8
    26 24 136 1 12 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0678 ordered_query1766 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0515 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 26 8 24 110 3 3 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0696 ordered_query0560 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 8 26 10 110 3 8 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1616 ordered_query1752 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 26 8 10 136 1 25 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1634 ordered_query0546 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1002 (by decide +kernel) )) scalar065_10)

theorem coefficient_0639_0583 :
    rowColumnCheck integerGrams directData pair0639 583 = true :=
  row_decoded_column integerGrams directData pair0639 pair0583 583 pair_query0583.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0639 pair0583 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0639
    pair0583 10 24 9 25 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0639.permutations pair_query0583.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0639 pair0583 639 583 230 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0639 pair_query0583
    holo_map230 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9 25 24 128 1 22 25 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0679 ordered_query1699 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0905 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    25 9 24 102 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0695 ordered_query0627 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 9 25 10 102 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1617
    ordered_query1685 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 25 9 10 128 1 35 32 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1633 ordered_query0613 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1432
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0639_0639 :
    rowColumnCheck integerGrams directData pair0639 639 = true :=
  row_decoded_column integerGrams directData pair0639 pair0639 639 pair_query0639.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0639 pair0639 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0639
    pair0639 10 24 10 24 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0639.permutations pair_query0639.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0639 pair0639 639 639 230 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0639 pair_query0639 holo_map230
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 24 24 0 0 10 24 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0680 ordered_query1632 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0694 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 24
    10 24 230 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0694 ordered_query0694 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 10 24 10 230 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1618
    ordered_query1618 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 24 10 10 0 0 24 10 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1632 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1618 (by decide +kernel) )) scalar056_13)

theorem coefficient_0639_0694 :
    rowColumnCheck integerGrams directData pair0639 694 = true :=
  row_decoded_column integerGrams directData pair0639 pair0694 694 pair_query0694.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0639 pair0694 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0639 pair0694 10 24 11 23 0 0 0 0 0 pair_query0639.permutations pair_query0694.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0639 pair0694 639 694 230 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0639 pair_query0694 holo_map230 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    11 23 24 8 1 22 5 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0681 ordered_query1565 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0885 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 23 11 24 238 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0693 ordered_query0761 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 11 23 10 238 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1619 ordered_query1551 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 23 11 10 8 1 15 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1631 ordered_query0747 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0632 (by decide +kernel) )) scalar065_10)

theorem coefficient_0639_0912 :
    rowColumnCheck integerGrams directData pair0639 912 = true :=
  row_decoded_column integerGrams directData pair0639 pair0912 912 pair_query0912.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0639 pair0912 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0639 pair0912 10 24 15 27 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0639.permutations
    pair_query0912.permutations (row_hnum_of_cached_queries integerGrams directData pair0639 pair0912 639 912 230 3 3 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0639
    pair_query0912 holo_map230 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 15 27 24 12 2 22 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0685 ordered_query1833 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0628 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    27 15 24 234 3 5 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0697 ordered_query1029 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 15 27 10 234 3 9 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1623 ordered_query1819 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24
    27 15 10 12 2 3 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1635 ordered_query1015 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0111 (by decide +kernel) )) scalar056_02)

theorem coefficient_0639_1118 :
    rowColumnCheck integerGrams directData pair0639 1118 = true :=
  row_decoded_column integerGrams directData pair0639 pair1118 1118 pair_query1118.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0639 pair1118 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0639 pair1118 10 24 19 35 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0639.permutations
    pair_query1118.permutations (row_hnum_of_cached_queries integerGrams directData pair0639 pair1118 639 1118 230 3 3 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0639
    pair_query1118 holo_map230 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 19 35 24 78 3 3 17 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0689 ordered_query2369 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    35 19 24 168 2 3 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0705 ordered_query1297 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 19 35 10 168 2 22 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1627 ordered_query2355 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0628 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 24 35 19 10 78 3 14 10 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1643 ordered_query1283 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) )) scalar056_01)

theorem coefficient_0639_1209 :
    rowColumnCheck integerGrams directData pair0639 1209 = true :=
  row_decoded_column integerGrams directData pair0639 pair1209 1209 pair_query1209.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0639 pair1209 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0639
    pair1209 10 24 21 33 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0639.permutations pair_query1209.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0639 pair1209 639 1209 230 3 3 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0639 pair_query1209
    holo_map230 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 21 33 24 138 2 3 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0691 ordered_query2235 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    33 21 24 108 3 3 17 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0703 ordered_query1431 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 21 33 10 108 3 14 10 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1629
    ordered_query2221 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 33 21 10 138 2 22 12 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1641 ordered_query1417 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0628
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0640_0028 :
    rowColumnCheck integerGrams directData pair0640 28 = true :=
  row_decoded_column integerGrams directData pair0640 pair0028 28 pair_query0028.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0640 pair0028 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0640 pair0028 10 25 0 28 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0640.permutations
    pair_query0028.permutations (row_hnum_of_cached_queries integerGrams directData pair0640 pair0028 640 28 102 2 3 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0640
    pair_query0028 holo_map102 holo_dim2 holo_nums2 entry_holo2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 0 28 25 204 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0670 ordered_query1901 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    28 0 25 170 2 3 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0698 ordered_query0025 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 0 28 10 170 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query1675
    ordered_query1886 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 28 0 10 204 2 3 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1703 ordered_query0010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0084
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0640_0287 :
    rowColumnCheck integerGrams directData pair0640 287 = true :=
  row_decoded_column integerGrams directData pair0640 pair0287 287 pair_query0287.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0640 pair0287 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0640 pair0287 10 25 4 29 0 0 0 0 0 pair_query0640.permutations pair_query0287.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0640 pair0287 640 287 102 2 3 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0640 pair_query0287 holo_map102 holo_dim2 holo_nums2 entry_holo2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    4 29 25 200 2 21 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0674 ordered_query1968 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 29 4 25 174 3 5 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0699 ordered_query0293 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 4 29 10 174 3 8 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1679 ordered_query1953 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 29 4 10 200 2 3 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1704 ordered_query0278 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) )) scalar065_10)

theorem coefficient_0640_0523 :
    rowColumnCheck integerGrams directData pair0640 523 = true :=
  row_decoded_column integerGrams directData pair0640 pair0523 523 pair_query0523.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0640 pair0523 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0640 pair0523 10 25 8 23 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0640.permutations
    pair_query0523.permutations (row_hnum_of_cached_queries integerGrams directData pair0640 pair0523 640 523 102 2 3 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0640
    pair_query0523 holo_map102 holo_dim2 holo_nums2 entry_holo2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8 23 25 136 1 12 5 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0678 ordered_query1566 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0485 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    23 8 25 238 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0693 ordered_query0561 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 8 23 10 238 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1683
    ordered_query1551 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 23 8 10 136 1 15 2 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1698 ordered_query0546 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0602
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0640_0582 :
    rowColumnCheck integerGrams directData pair0640 582 = true :=
  row_decoded_column integerGrams directData pair0640 pair0582 582 pair_query0582.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0640 pair0582 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0640 pair0582 10 25 9 24 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0640.permutations
    pair_query0582.permutations (row_hnum_of_cached_queries integerGrams directData pair0640 pair0582 640 582 102 2 3 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0640
    pair_query0582 holo_map102 holo_dim2 holo_nums2 entry_holo2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9 24 25 128 1 22 35 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0679 ordered_query1633 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0915 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 24 9 25 230 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0694 ordered_query0628 mixed_map230
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 9 24 10 230 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1684 ordered_query1618 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 25 24 9 10 128 1 25 32 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1699 ordered_query0613 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1032 (by decide +kernel) )) scalar063_00)

theorem coefficient_0640_0640 :
    rowColumnCheck integerGrams directData pair0640 640 = true :=
  row_decoded_column integerGrams directData pair0640 pair0640 640 pair_query0640.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0640 pair0640 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0640
    pair0640 10 25 10 25 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0640.permutations pair_query0640.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0640 pair0640 640 640 102 2 3 3 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0640 pair_query0640 holo_map102
    holo_dim2 holo_nums2 entry_holo2_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 25 25 0 0 10 25 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query0680 ordered_query1700 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0695 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 25
    10 25 102 2 3 3 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0695 ordered_query0695 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 10 25 10 102 2 12 12 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1685
    ordered_query1685 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 25 10 10 0 0 25 10 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1700 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1685 (by decide +kernel) )) scalar063_06)

theorem coefficient_0640_0697 :
    rowColumnCheck integerGrams directData pair0640 697 = true :=
  row_decoded_column integerGrams directData pair0640 pair0697 697 pair_query0697.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0640 pair0697 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0640 pair0697 10 25 11 26 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0640.permutations
    pair_query0697.permutations (row_hnum_of_cached_queries integerGrams directData pair0640 pair0697 640 697 102 2 3 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0640
    pair_query0697 holo_map102 holo_dim2 holo_nums2 entry_holo2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 11 26 25 8 1 22 35 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0681 ordered_query1767 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0915 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    26 11 25 110 3 3 4 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0696 ordered_query0762 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 11 26 10 110 3 9 10 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1686
    ordered_query1752 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 26 11 10 8 1 25 32 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1701 ordered_query0747 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1032
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0640_0753 :
    rowColumnCheck integerGrams directData pair0640 753 = true :=
  row_decoded_column integerGrams directData pair0640 pair0753 753 pair_query0753.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0640 pair0753 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0640 pair0753 10 25 12 27 0 0 0 0 0 pair_query0640.permutations pair_query0753.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0640 pair0753 640 753 102 2 3 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0640 pair_query0753 holo_map102 holo_dim2 holo_nums2 entry_holo2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    12 27 25 140 2 21 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0682 ordered_query1834 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 27 12 25 234 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0697 ordered_query0829 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 12 27 10 234 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1687 ordered_query1819 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 27 12 10 140 2 3 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1702 ordered_query0814 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) )) scalar065_10)

theorem coefficient_0640_0971 :
    rowColumnCheck integerGrams directData pair0640 971 = true :=
  row_decoded_column integerGrams directData pair0640 pair0971 971 pair_query0971.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0640 pair0971 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0640 pair0971 10 25 16 35 0 0 0 0 0 pair_query0640.permutations pair_query0971.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0640 pair0971 640 971 102 2 3 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0640 pair_query0971 holo_map102 holo_dim2 holo_nums2 entry_holo2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    16 35 25 206 3 2 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0686 ordered_query2370 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 35 16 25 168 2 3 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0705 ordered_query1097 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 16 35 10 168 2 21 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1691 ordered_query2355
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 35 16 10 206 3 14 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1710 ordered_query1082 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_0640_1166 :
    rowColumnCheck integerGrams directData pair0640 1166 = true :=
  row_decoded_column integerGrams directData pair0640 pair1166 1166 pair_query1166.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0640 pair1166 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0640 pair1166 10 25 20 36 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0640.permutations
    pair_query1166.permutations (row_hnum_of_cached_queries integerGrams directData pair0640 pair1166 640 1166 102 2 3 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0640
    pair_query1166 holo_map102 holo_dim2 holo_nums2 entry_holo2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 20 36 25 202 3 5 17 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0690 ordered_query2437 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    36 20 25 172 3 5 17 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0706 ordered_query1365 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 20 36 10 172 3 14 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1695
    ordered_query2422 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 36 20 10 202 3 14 13 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1711 ordered_query1350 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265
    (by decide +kernel) )) scalar063_02)

theorem coefficient_0640_1206 :
    rowColumnCheck integerGrams directData pair0640 1206 = true :=
  row_decoded_column integerGrams directData pair0640 pair1206 1206 pair_query1206.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0640 pair1206 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0640 pair1206 10 25 21 30 0 0 0 0 0 pair_query0640.permutations pair_query1206.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0640 pair1206 640 1206 102 2 3 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0640 pair_query1206 holo_map102 holo_dim2 holo_nums2 entry_holo2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    10 21 30 25 138 2 3 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0691 ordered_query2035 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 30 21 25 236 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0700 ordered_query1432 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 21 30 10 236 3 14 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1696 ordered_query2020 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 30 21 10 138 2 21 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1705 ordered_query1417 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) )) scalar065_10)

theorem coefficient_0640_1255 :
    rowColumnCheck integerGrams directData pair0640 1255 = true :=
  row_decoded_column integerGrams directData pair0640 pair1255 1255 pair_query1255.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0640 pair1255 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0640
    pair1255 10 25 22 34 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0640.permutations pair_query1255.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0640 pair1255 640 1255 102 2 3 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0640 pair_query1255 holo_map102
    holo_dim2 holo_nums2 entry_holo2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 22 34 25 142 3 5 17 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0692 ordered_query2303 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 34 22 25 232 3 5 17 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0704 ordered_query1499 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 22 34 10 232 3 14 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1697 ordered_query2288
    mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 34 22 10 142 3 14 13 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1709 ordered_query1484 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265 (by decide +kernel) )) scalar063_01)

theorem coefficient_0640_1956 :
    rowColumnCheck integerGrams directData pair0640 1956 = true :=
  row_decoded_column integerGrams directData pair0640 pair1956 1956 pair_query1956.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0640 pair1956 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0640 pair1956 10 25 42 45 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0640.permutations
    pair_query1956.permutations (row_hnum_of_cached_queries integerGrams directData pair0640 pair1956 640 1956 102 2 3 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0640
    pair_query1956 holo_map102 holo_dim2 holo_nums2 entry_holo2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 42 45 25 137 2 3 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0712 ordered_query3040 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    45 42 25 239 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0715 ordered_query2839 mixed_map239 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 42 45 10 239 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1717
    ordered_query3025 mixed_map239 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 45 42 10 137 2 6 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1720 ordered_query2824 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0180
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0640_2161 :
    rowColumnCheck integerGrams directData pair0640 2161 = true :=
  row_decoded_column integerGrams directData pair0640 pair2161 2161 pair_query2161.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0640 pair2161 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0640 pair2161 10 25 52 55 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0640.permutations
    pair_query2161.permutations (row_hnum_of_cached_queries integerGrams directData pair0640 pair2161 640 2161 102 2 3 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0640
    pair_query2161 holo_map102 holo_dim2 holo_nums2 entry_holo2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 52 55 25 153 2 3 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0722 ordered_query3710 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    55 52 25 255 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0725 ordered_query3509 mixed_map255 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 52 55 10 255 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1727
    ordered_query3695 mixed_map255 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 55 52 10 153 2 6 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1730 ordered_query3494 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0180
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0640_2266 :
    rowColumnCheck integerGrams directData pair0640 2266 = true :=
  row_decoded_column integerGrams directData pair0640 pair2266 2266 pair_query2266.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0640 pair2266 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0640 pair2266 10 25 62 65 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0640.permutations
    pair_query2266.permutations (row_hnum_of_cached_queries integerGrams directData pair0640 pair2266 640 2266 102 2 3 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0640
    pair_query2266 holo_map102 holo_dim2 holo_nums2 entry_holo2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 62 65 25 152 2 3 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0732 ordered_query4380 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0099 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 10 65 62 25 254 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0735 ordered_query4179 mixed_map254 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 62 65 10 254 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query1737 ordered_query4365 mixed_map254 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25
    65 62 10 152 2 6 12 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1740 ordered_query4164 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0180 (by decide +kernel) )) scalar063_05)

theorem coefficient_0641_0094 :
    rowColumnCheck integerGrams directData pair0641 94 = true :=
  row_decoded_column integerGrams directData pair0641 pair0094 94 pair_query0094.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0641 pair0094 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0641 pair0094 10 26 1 28 0 0 0 0 0 pair_query0641.permutations pair_query0094.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0641 pair0094 641 94 110 3 3 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0641 pair_query0094 holo_map110 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 1 28
    26 196 2 18 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0671 ordered_query1902 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 28 1 26 170 2 3 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0698 ordered_query0093 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 1 28 10 170 2 19 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1743 ordered_query1886 mixed_map170 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 28 1 10 196 2 3 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1770 ordered_query0077 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0093 (by decide +kernel) )) scalar065_10)

theorem coefficient_0641_0349 :
    rowColumnCheck integerGrams directData pair0641 349 = true :=
  row_decoded_column integerGrams directData pair0641 pair0349 349 pair_query0349.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0641 pair0349 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0641 pair0349 10 26 5 29 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0641.permutations
    pair_query0349.permutations (row_hnum_of_cached_queries integerGrams directData pair0641 pair0349 641 349 110 3 3 5 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0641
    pair_query0349 holo_map110 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 5 29 26 192 2 22 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0675 ordered_query1969 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0628 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    29 5 26 174 3 5 3 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0699 ordered_query0361 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 5 29 10 174 3 10 13 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1747
    ordered_query1953 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 29 5 10 192 2 3 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1771 ordered_query0345 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0111
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0641_0524 :
    rowColumnCheck integerGrams directData pair0641 524 = true :=
  row_decoded_column integerGrams directData pair0641 pair0524 524 pair_query0524.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0641 pair0524 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0641 pair0524 10 26 8 24 0 0 0 0 0 pair_query0641.permutations pair_query0524.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0641 pair0524 641 524 110 3 3 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0641 pair_query0524 holo_map110 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8 24
    26 136 1 12 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0678 ordered_query1634 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0505 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 24 8 26 230 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0694 ordered_query0562 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 8 24 10 230 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1750 ordered_query1618 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 24 8 10 136 1 35 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1766 ordered_query0546 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1402 (by decide +kernel) )) scalar065_10)

theorem coefficient_0641_0581 :
    rowColumnCheck integerGrams directData pair0641 581 = true :=
  row_decoded_column integerGrams directData pair0641 pair0581 581 pair_query0581.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0641 pair0581 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0641 pair0581 10 26 9 23 0 0 0 0 0 pair_query0641.permutations pair_query0581.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0641 pair0581 641 581 110 3 3 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0641 pair_query0581 holo_map110 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9 23
    26 128 1 22 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0679 ordered_query1567 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0885 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 23 9 26 238 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0693 ordered_query0629 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 9 23 10 238 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1751 ordered_query1551 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 23 9 10 128 1 15 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1765 ordered_query0613
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0632 (by decide +kernel) )) scalar065_10)

theorem coefficient_0641_0641 :
    rowColumnCheck integerGrams directData pair0641 641 = true :=
  row_decoded_column integerGrams directData pair0641 pair0641 641 pair_query0641.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0641 pair0641 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0641
    pair0641 10 26 10 26 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0641.permutations pair_query0641.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0641 pair0641 641 641 110 3 3 3 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0641 pair_query0641 holo_map110 holo_dim3
    holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 26 26 0 0 10 26 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0680
    ordered_query1768 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0696 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 26 10 26 110 3 3 3 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0696 ordered_query0696 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0057
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 10 26 10 110 3 10 10 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1752 ordered_query1752
    mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 26 10 10 0 0 26 10 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1768 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1752 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0641_0696 :
    rowColumnCheck integerGrams directData pair0641 696 = true :=
  row_decoded_column integerGrams directData pair0641 pair0696 696 pair_query0696.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0641 pair0696 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0641
    pair0696 10 26 11 25 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0641.permutations pair_query0696.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0641 pair0696 641 696 110 3 3 4 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0641 pair_query0696 holo_map110
    holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 11 25 26 8 1 22 25 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0681 ordered_query1701 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0905 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 25 11 26 102 2 3 4 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0695 ordered_query0763 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0088
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 11 25 10 102 2 13 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1753 ordered_query1685
    mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 25 11 10 8 1 35 32 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1767 ordered_query0747 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1432 (by decide +kernel) )) scalar036_01)

theorem coefficient_0641_0807 :
    rowColumnCheck integerGrams directData pair0641 807 = true :=
  row_decoded_column integerGrams directData pair0641 pair0807 807 pair_query0807.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0641 pair0807 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0641
    pair0807 10 26 13 27 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0641.permutations pair_query0807.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0641 pair0807 641 807 110 3 3 6 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0641 pair_query0807 holo_map110
    holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 13 27 26 132 2 22 12 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0683 ordered_query1835 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0628 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 27 13 26 234 3 5 3 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0697 ordered_query0897 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0093
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 13 27 10 234 3 10 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1755 ordered_query1819
    mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 27 13 10 132 2 3 27 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1769 ordered_query0881 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0111 (by decide +kernel) )) scalar056_06)

theorem coefficient_0641_1021 :
    rowColumnCheck integerGrams directData pair0641 1021 = true :=
  row_decoded_column integerGrams directData pair0641 pair1021 1021 pair_query1021.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0641 pair1021 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0641
    pair1021 10 26 17 35 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0641.permutations pair_query1021.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0641 pair1021 641 1021 110 3 3 7 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0641 pair_query1021 holo_map110
    holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 17 35 26 198 3 3 17 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0687 ordered_query2371 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 35 17 26 168 2 3 26 28 1
    1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0705 ordered_query1165 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 17 35 10 168 2 23 12 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1759
    ordered_query2355 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0656 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 35 17 10 198 3 14 10
    18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1777 ordered_query1149 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0641_1207 :
    rowColumnCheck integerGrams directData pair0641 1207 = true :=
  row_decoded_column integerGrams directData pair0641 pair1207 1207 pair_query1207.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0641 pair1207 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0641 pair1207 10 26 21 31 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0641.permutations
    pair_query1207.permutations (row_hnum_of_cached_queries integerGrams directData pair0641 pair1207 641 1207 110 3 3 8 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0641
    pair_query1207 holo_map110 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 21 31 26 138 2 3 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0691 ordered_query2103 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    31 21 26 228 3 3 17 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0701 ordered_query1433 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 21 31 10 228 3 14 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1763 ordered_query2087 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26
    31 21 10 138 2 23 12 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1773 ordered_query1417 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0656 (by decide +kernel) )) scalar056_02)

theorem coefficient_0642_0160 :
    rowColumnCheck integerGrams directData pair0642 160 = true :=
  row_decoded_column integerGrams directData pair0642 pair0160 160 pair_query0160.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0642 pair0160 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0642 pair0160 10 27 2 29 0 0 0 0 0 pair_query0642.permutations pair_query0160.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0642 pair0160 642 160 234 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0642 pair_query0160 holo_map234 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2
    29 27 68 1 12 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0672 ordered_query1970 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0515 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 29 2 27 174 3 5 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0699 ordered_query0161 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 2 29 10 174 3 11 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1811 ordered_query1953 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 29 2 10 68 1 25 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1838 ordered_query0144 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1002 (by decide +kernel) )) scalar065_10)

theorem coefficient_0642_0409 :
    rowColumnCheck integerGrams directData pair0642 409 = true :=
  row_decoded_column integerGrams directData pair0642 pair0409 409 pair_query0409.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0642 pair0409 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0642
    pair0409 10 27 6 28 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0642.permutations pair_query0409.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0642 pair0409 642 409 234 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0642 pair_query0409
    holo_map234 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6 28 27 64 1 22 25 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0676 ordered_query1903 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0905 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    28 6 27 170 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0698 ordered_query0429 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 6 28 10 170 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1815
    ordered_query1886 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 28 6 10 64 1 35 32 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1837 ordered_query0412 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1432
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0642_0642 :
    rowColumnCheck integerGrams directData pair0642 642 = true :=
  row_decoded_column integerGrams directData pair0642 pair0642 642 pair_query0642.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0642 pair0642 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0642
    pair0642 10 27 10 27 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0642.permutations pair_query0642.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0642 pair0642 642 642 234 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0642 pair_query0642 holo_map234
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 27 27 0 0 10 27 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0680 ordered_query1836 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0697 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 27
    10 27 234 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0697 ordered_query0697 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 10 27 10 234 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1819
    ordered_query1819 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 27 10 10 0 0 27 10 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1836 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1819 (by decide +kernel) )) scalar056_13)

theorem coefficient_0642_0751 :
    rowColumnCheck integerGrams directData pair0642 751 = true :=
  row_decoded_column integerGrams directData pair0642 pair0751 751 pair_query0751.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0642 pair0751 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0642 pair0751 10 27 12 25 0 0 0 0 0 pair_query0642.permutations pair_query0751.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0642 pair0751 642 751 234 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0642 pair_query0751 holo_map234 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    12 25 27 140 2 21 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0682 ordered_query1702 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0591 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 25 12 27 102 2 3 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0695 ordered_query0831 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 12 25 10 102 2 18 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1821 ordered_query1685 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 25 12 10 140 2 12 24 28 1 1 0 0 IntegerQuarticData.mixed2
    ordered_query1834 ordered_query0814 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0360 (by decide +kernel) )) scalar065_10)

theorem coefficient_0642_0806 :
    rowColumnCheck integerGrams directData pair0642 806 = true :=
  row_decoded_column integerGrams directData pair0642 pair0806 806 pair_query0806.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0642 pair0806 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0642
    pair0806 10 27 13 26 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0642.permutations pair_query0806.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0642 pair0806 642 806 234 3 5 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0642 pair_query0806
    holo_map234 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 13 26 27 132 2 22 3 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0683 ordered_query1769 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0619 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    26 13 27 110 3 3 6 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0696 ordered_query0898 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 13 26 10 110 3 12 10 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1822
    ordered_query1752 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 26 13 10 132 2 12 27 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1835 ordered_query0881 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0363
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0642_0856 :
    rowColumnCheck integerGrams directData pair0642 856 = true :=
  row_decoded_column integerGrams directData pair0642 pair0856 856 pair_query0856.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0642 pair0856 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0642 pair0856 10 27 14 23 0 0 0 0 0 pair_query0642.permutations pair_query0856.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0642 pair0856 642 856 234 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0642 pair_query0856 holo_map234 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    14 23 27 4 1 22 5 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0684 ordered_query1568 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0885 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 23 14 27 238 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0693 ordered_query0965 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 14 23 10 238 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1823 ordered_query1551 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 23 14 10 4 1 15 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1832 ordered_query0948 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0632 (by decide +kernel) )) scalar065_10)

theorem coefficient_0642_0909 :
    rowColumnCheck integerGrams directData pair0642 909 = true :=
  row_decoded_column integerGrams directData pair0642 pair0909 909 pair_query0909.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0642 pair0909 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0642 pair0909 10 27 15 24 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0642.permutations
    pair_query0909.permutations (row_hnum_of_cached_queries integerGrams directData pair0642 pair0909 642 909 234 3 5 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0642
    pair_query0909 holo_map234 holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 15 24 27 12 2 22 3 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0685 ordered_query1635 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0619 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    24 15 27 230 3 3 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0694 ordered_query1032 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 15 24 10 230 3 12 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1824 ordered_query1618 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    24 15 10 12 2 12 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1833 ordered_query1015 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0363 (by decide +kernel) )) scalar056_02)

theorem coefficient_0642_1071 :
    rowColumnCheck integerGrams directData pair0642 1071 = true :=
  row_decoded_column integerGrams directData pair0642 pair1071 1071 pair_query1071.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0642 pair1071 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0642
    pair1071 10 27 18 36 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0642.permutations pair_query1071.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0642 pair1071 642 1071 234 3 5 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0642 pair_query1071
    holo_map234 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 18 36 27 70 2 3 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0688 ordered_query2439 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    36 18 27 172 3 5 16 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0706 ordered_query1233 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 18 36 10 172 3 15 13 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1827
    ordered_query2422 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 36 18 10 70 2 22 12 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1845 ordered_query1216 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0628
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0642_1253 :
    rowColumnCheck integerGrams directData pair0642 1253 = true :=
  row_decoded_column integerGrams directData pair0642 pair1253 1253 pair_query1253.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0642 pair1253 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0642 pair1253 10 27 22 32 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0642.permutations
    pair_query1253.permutations (row_hnum_of_cached_queries integerGrams directData pair0642 pair1253 642 1253 234 3 5 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0642
    pair_query1253 holo_map234 holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 22 32 27 142 3 5 16 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0692 ordered_query2171 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    32 22 27 100 2 3 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0702 ordered_query1501 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 22 32 10 100 2 22 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1831 ordered_query2154 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0628 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 27 32 22 10 142 3 15 13 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1841 ordered_query1484 mixed_map142 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) )) scalar056_01)

theorem coefficient_0643_0025 :
    rowColumnCheck integerGrams directData pair0643 25 = true :=
  row_decoded_column integerGrams directData pair0643 pair0025 25 pair_query0025.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0643 pair0025 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0643 pair0025 10 28 0 25 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0643.permutations
    pair_query0025.permutations (row_hnum_of_cached_queries integerGrams directData pair0643 pair0025 643 25 170 2 3 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0643
    pair_query0025 holo_map170 holo_dim2 holo_nums2 entry_holo2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 0 25 28 204 2 17 3 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0670 ordered_query1703 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0479 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    25 0 28 102 2 3 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0695 ordered_query0028 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 0 25 10 102 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query1876
    ordered_query1685 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 25 0 10 204 2 12 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1901 ordered_query0010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0336
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0643_0092 :
    rowColumnCheck integerGrams directData pair0643 92 = true :=
  row_decoded_column integerGrams directData pair0643 pair0092 92 pair_query0092.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0643 pair0092 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0643 pair0092 10 28 1 26 0 0 0 0 0 pair_query0643.permutations pair_query0092.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0643 pair0092 643 92 170 2 3 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0643 pair_query0092 holo_map170 holo_dim2 holo_nums2 entry_holo2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 1
    26 28 196 2 18 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0671 ordered_query1770 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0507 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 26 1 28 110 3 3 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0696 ordered_query0095 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 1 26 10 110 3 11 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1877 ordered_query1752 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 26 1 10 196 2 12 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1902 ordered_query0077 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0345 (by decide +kernel) )) scalar065_10)

theorem coefficient_0643_0154 :
    rowColumnCheck integerGrams directData pair0643 154 = true :=
  row_decoded_column integerGrams directData pair0643 pair0154 154 pair_query0154.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0643 pair0154 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0643 pair0154 10 28 2 23 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0643.permutations
    pair_query0154.permutations (row_hnum_of_cached_queries integerGrams directData pair0643 pair0154 643 154 170 2 3 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0643
    pair_query0154 holo_map170 holo_dim2 holo_nums2 entry_holo2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2 23 28 68 1 12 5 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0672 ordered_query1569 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0485 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    23 2 28 238 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0693 ordered_query0162 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 2 23 10 238 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1878
    ordered_query1551 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 23 2 10 68 1 15 2 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1899 ordered_query0144 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0602
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0643_0219 :
    rowColumnCheck integerGrams directData pair0643 219 = true :=
  row_decoded_column integerGrams directData pair0643 pair0219 219 pair_query0219.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0643 pair0219 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0643 pair0219 10 28 3 24 0 0 0 0 0 pair_query0643.permutations pair_query0219.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0643 pair0219 643 219 170 2 3 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0643 pair_query0219 holo_map170 holo_dim2 holo_nums2 entry_holo2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    3 24 28 76 2 18 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0673 ordered_query1636 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0507 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 24 3 28 230 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0694 ordered_query0229 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 3 24 10 230 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1879 ordered_query1618 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 24 3 10 76 2 12 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1900 ordered_query0211 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0345 (by decide +kernel) )) scalar065_10)

theorem coefficient_0643_0408 :
    rowColumnCheck integerGrams directData pair0643 408 = true :=
  row_decoded_column integerGrams directData pair0643 pair0408 408 pair_query0408.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0643 pair0408 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0643 pair0408 10 28 6 27 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0643.permutations
    pair_query0408.permutations (row_hnum_of_cached_queries integerGrams directData pair0643 pair0408 643 408 170 2 3 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0643
    pair_query0408 holo_map170 holo_dim2 holo_nums2 entry_holo2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6 27 28 64 1 22 35 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0676 ordered_query1837 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0915 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 27 6 28 234 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0697 ordered_query0430 mixed_map234
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 6 27 10 234 3 12 13 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1882 ordered_query1819 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 27 6 10 64 1 25 32 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1903 ordered_query0412 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1032 (by decide +kernel) )) scalar063_00)

theorem coefficient_0643_0643 :
    rowColumnCheck integerGrams directData pair0643 643 = true :=
  row_decoded_column integerGrams directData pair0643 pair0643 643 pair_query0643.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0643 pair0643 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0643
    pair0643 10 28 10 28 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0643.permutations pair_query0643.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0643 pair0643 643 643 170 2 3 3 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0643 pair_query0643 holo_map170
    holo_dim2 holo_nums2 entry_holo2_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 28 28 0 0 10 28 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query0680 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0698 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 28
    10 28 170 2 3 3 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0698 ordered_query0698 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 10 28 10 170 2 12 12 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1886
    ordered_query1886 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 10 10 0 0 28 10 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1904 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1886 (by decide +kernel) )) scalar063_06)

theorem coefficient_0643_0862 :
    rowColumnCheck integerGrams directData pair0643 862 = true :=
  row_decoded_column integerGrams directData pair0643 pair0862 862 pair_query0862.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0643 pair0862 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0643 pair0862 10 28 14 29 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0643.permutations
    pair_query0862.permutations (row_hnum_of_cached_queries integerGrams directData pair0643 pair0862 643 862 170 2 3 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0643
    pair_query0862 holo_map170 holo_dim2 holo_nums2 entry_holo2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 14 29 28 4 1 22 35 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0684 ordered_query1971 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0915 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    29 14 28 174 3 5 6 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0699 ordered_query0966 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 14 29 10 174 3 12 13 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1890
    ordered_query1953 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 29 14 10 4 1 25 32 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1905 ordered_query0948 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1032
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0643_0968 :
    rowColumnCheck integerGrams directData pair0643 968 = true :=
  row_decoded_column integerGrams directData pair0643 pair0968 968 pair_query0968.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0643 pair0968 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0643 pair0968 10 28 16 32 0 0 0 0 0 pair_query0643.permutations pair_query0968.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0643 pair0968 643 968 170 2 3 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0643 pair_query0968 holo_map170 holo_dim2 holo_nums2 entry_holo2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    16 32 28 206 3 2 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0686 ordered_query2172 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 32 16 28 100 2 3 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0702 ordered_query1100 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 16 32 10 100 2 21 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1892 ordered_query2154
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 32 16 10 206 3 15 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1908 ordered_query1082 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_0643_1019 :
    rowColumnCheck integerGrams directData pair0643 1019 = true :=
  row_decoded_column integerGrams directData pair0643 pair1019 1019 pair_query1019.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0643 pair1019 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0643 pair1019 10 28 17 33 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0643.permutations
    pair_query1019.permutations (row_hnum_of_cached_queries integerGrams directData pair0643 pair1019 643 1019 170 2 3 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0643
    pair_query1019 holo_map170 holo_dim2 holo_nums2 entry_holo2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 17 33 28 198 3 3 16 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0687 ordered_query2239 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    33 17 28 108 3 3 16 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0703 ordered_query1167 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 17 33 10 108 3 15 10 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1893
    ordered_query2221 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 33 17 10 198 3 15 10 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1909 ordered_query1149 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280
    (by decide +kernel) )) scalar063_02)

theorem coefficient_0643_1065 :
    rowColumnCheck integerGrams directData pair0643 1065 = true :=
  row_decoded_column integerGrams directData pair0643 pair1065 1065 pair_query1065.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0643 pair1065 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0643 pair1065 10 28 18 30 0 0 0 0 0 pair_query0643.permutations pair_query1065.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0643 pair1065 643 1065 170 2 3 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0643 pair_query1065 holo_map170 holo_dim2 holo_nums2 entry_holo2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    10 18 30 28 70 2 3 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0688 ordered_query2038 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 30 18 28 236 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0700 ordered_query1234 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 18 30 10 236 3 15 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1894 ordered_query2020 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 30 18 10 70 2 21 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1906 ordered_query1216 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) )) scalar065_10)

theorem coefficient_0643_1114 :
    rowColumnCheck integerGrams directData pair0643 1114 = true :=
  row_decoded_column integerGrams directData pair0643 pair1114 1114 pair_query1114.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0643 pair1114 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0643
    pair1114 10 28 19 31 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0643.permutations pair_query1114.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0643 pair1114 643 1114 170 2 3 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0643 pair_query1114 holo_map170
    holo_dim2 holo_nums2 entry_holo2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 19 31 28 78 3 3 16 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0689 ordered_query2105 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 31 19 28 228 3 3 16 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0701 ordered_query1301 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 19 31 10 228 3 15 10 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1895 ordered_query2087
    mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 31 19 10 78 3 15 10 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1907 ordered_query1283 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280 (by decide +kernel) )) scalar063_01)

theorem coefficient_0643_1878 :
    rowColumnCheck integerGrams directData pair0643 1878 = true :=
  row_decoded_column integerGrams directData pair0643 pair1878 1878 pair_query1878.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0643 pair1878 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0643 pair1878 10 28 39 45 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0643.permutations
    pair_query1878.permutations (row_hnum_of_cached_queries integerGrams directData pair0643 pair1878 643 1878 170 2 3 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0643
    pair_query1878 holo_map170 holo_dim2 holo_nums2 entry_holo2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 39 45 28 69 2 3 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0709 ordered_query3043 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    45 39 28 239 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0715 ordered_query2641 mixed_map239 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 39 45 10 239 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1915
    ordered_query3025 mixed_map239 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 45 39 10 69 2 6 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1921 ordered_query2623 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0180
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0643_2113 :
    rowColumnCheck integerGrams directData pair0643 2113 = true :=
  row_decoded_column integerGrams directData pair0643 pair2113 2113 pair_query2113.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0643 pair2113 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0643 pair2113 10 28 49 55 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0643.permutations
    pair_query2113.permutations (row_hnum_of_cached_queries integerGrams directData pair0643 pair2113 643 2113 170 2 3 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0643
    pair_query2113 holo_map170 holo_dim2 holo_nums2 entry_holo2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 49 55 28 85 2 3 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0719 ordered_query3713 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    55 49 28 255 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0725 ordered_query3311 mixed_map255 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 49 55 10 255 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1925
    ordered_query3695 mixed_map255 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 55 49 10 85 2 6 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1931 ordered_query3293 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0180
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0643_2248 :
    rowColumnCheck integerGrams directData pair0643 2248 = true :=
  row_decoded_column integerGrams directData pair0643 pair2248 2248 pair_query2248.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0643 pair2248 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0643 pair2248 10 28 59 65 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0643.permutations
    pair_query2248.permutations (row_hnum_of_cached_queries integerGrams directData pair0643 pair2248 643 2248 170 2 3 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0643
    pair_query2248 holo_map170 holo_dim2 holo_nums2 entry_holo2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 59 65 28 84 2 3 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0729 ordered_query4383 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0099 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 10 65 59 28 254 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0735 ordered_query3981 mixed_map254 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 59 65 10 254 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query1935 ordered_query4365 mixed_map254 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    65 59 10 84 2 6 12 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1941 ordered_query3963 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0180 (by decide +kernel) )) scalar063_05)

theorem coefficient_0644_0158 :
    rowColumnCheck integerGrams directData pair0644 158 = true :=
  row_decoded_column integerGrams directData pair0644 pair0158 158 pair_query0158.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0644 pair0158 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0644 pair0158 10 29 2 27 0 0 0 0 0 pair_query0644.permutations pair_query0158.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0644 pair0158 644 158 174 3 5 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0644 pair_query0158 holo_map174 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2 27
    29 68 1 12 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0672 ordered_query1838 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0505 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 27 2 29 234 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0697 ordered_query0163 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 2 27 10 234 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1945 ordered_query1819 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 27 2 10 68 1 35 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1970 ordered_query0144 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1402 (by decide +kernel) )) scalar065_10)

theorem coefficient_0644_0283 :
    rowColumnCheck integerGrams directData pair0644 283 = true :=
  row_decoded_column integerGrams directData pair0644 pair0283 283 pair_query0283.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0644 pair0283 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0644 pair0283 10 29 4 25 0 0 0 0 0 pair_query0644.permutations pair_query0283.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0644 pair0283 644 283 174 3 5 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0644 pair_query0283 holo_map174 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 4 25
    29 200 2 21 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0674 ordered_query1704 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0591 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 25 4 29 102 2 3 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0695 ordered_query0297 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 4 25 10 102 2 19 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1947 ordered_query1685 mixed_map102 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 25 4 10 200 2 12 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1968 ordered_query0278
    mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0360 (by decide +kernel) )) scalar065_10)

theorem coefficient_0644_0346 :
    rowColumnCheck integerGrams directData pair0644 346 = true :=
  row_decoded_column integerGrams directData pair0644 pair0346 346 pair_query0346.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0644 pair0346 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0644 pair0346 10 29 5 26 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0644.permutations
    pair_query0346.permutations (row_hnum_of_cached_queries integerGrams directData pair0644 pair0346 644 346 174 3 5 3 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0644
    pair_query0346 holo_map174 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 5 26 29 192 2 22 3 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0675 ordered_query1771 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0619 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    26 5 29 110 3 3 5 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0696 ordered_query0364 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 5 26 10 110 3 13 10 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1948
    ordered_query1752 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 26 5 10 192 2 12 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1969 ordered_query0345 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0363
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0644_0404 :
    rowColumnCheck integerGrams directData pair0644 404 = true :=
  row_decoded_column integerGrams directData pair0644 pair0404 404 pair_query0404.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0644 pair0404 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0644 pair0404 10 29 6 23 0 0 0 0 0 pair_query0644.permutations pair_query0404.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0644 pair0404 644 404 174 3 5 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0644 pair_query0404 holo_map174 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6 23
    29 64 1 22 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0676 ordered_query1570 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0885 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 10 23 6 29 238 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0693 ordered_query0431 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0041
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 6 23 10 238 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1949 ordered_query1551 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 23 6 10 64 1 15 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1966 ordered_query0412 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0632 (by decide +kernel) )) scalar065_10)

theorem coefficient_0644_0465 :
    rowColumnCheck integerGrams directData pair0644 465 = true :=
  row_decoded_column integerGrams directData pair0644 pair0465 465 pair_query0465.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0644 pair0465 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0644
    pair0465 10 29 7 24 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0644.permutations pair_query0465.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0644 pair0465 644 465 174 3 5 4 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0644 pair_query0465 holo_map174
    holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 7 24 29 72 2 22 3 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0677 ordered_query1637 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0619 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 24 7 29 230 3 3 5 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0694 ordered_query0498 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0059
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 7 24 10 230 3 13 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1950 ordered_query1618
    mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 24 7 10 72 2 12 27 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1967 ordered_query0479 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0363 (by decide +kernel) )) scalar056_06)

theorem coefficient_0644_0644 :
    rowColumnCheck integerGrams directData pair0644 644 = true :=
  row_decoded_column integerGrams directData pair0644 pair0644 644 pair_query0644.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0644 pair0644 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0644
    pair0644 10 29 10 29 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0644.permutations pair_query0644.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0644 pair0644 644 644 174 3 5 5 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0644 pair_query0644 holo_map174 holo_dim3
    holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 29 29 0 0 10 29 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0680
    ordered_query1972 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0699 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 29 10 29 174 3 5 5 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0699 ordered_query0699 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0095
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 10 29 10 174 3 13 13 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1953 ordered_query1953
    mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 29 10 10 0 0 29 10 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1972 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1953 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0644_0861 :
    rowColumnCheck integerGrams directData pair0644 861 = true :=
  row_decoded_column integerGrams directData pair0644 pair0861 861 pair_query0861.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0644 pair0861 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0644
    pair0861 10 29 14 28 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0644.permutations pair_query0861.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0644 pair0861 644 861 174 3 5 6 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0644 pair_query0861 holo_map174
    holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 14 28 29 4 1 22 25 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0684 ordered_query1905 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0905 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 28 14 29 170 2 3 4 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0698 ordered_query0967 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0088
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 14 28 10 170 2 13 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1957 ordered_query1886
    mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 28 14 10 4 1 35 32 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1971 ordered_query0948 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1432 (by decide +kernel) )) scalar036_01)

theorem coefficient_0644_1069 :
    rowColumnCheck integerGrams directData pair0644 1069 = true :=
  row_decoded_column integerGrams directData pair0644 pair1069 1069 pair_query1069.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0644 pair1069 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0644 pair1069 10 29 18 34 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0644.permutations
    pair_query1069.permutations (row_hnum_of_cached_queries integerGrams directData pair0644 pair1069 644 1069 174 3 5 7 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0644
    pair_query1069 holo_map174 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 18 34 29 70 2 3 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0688 ordered_query2307 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    34 18 29 232 3 5 16 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0704 ordered_query1235 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 18 34 10 232 3 15 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1961 ordered_query2288 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    34 18 10 70 2 23 12 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1977 ordered_query1216 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0656 (by decide +kernel) )) scalar056_02)

theorem coefficient_0644_1162 :
    rowColumnCheck integerGrams directData pair0644 1162 = true :=
  row_decoded_column integerGrams directData pair0644 pair1162 1162 pair_query1162.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0644 pair1162 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0644
    pair1162 10 29 20 32 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0644.permutations pair_query1162.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0644 pair1162 644 1162 174 3 5 8 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0644 pair_query1162 holo_map174
    holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 20 32 29 202 3 5 16 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0690 ordered_query2173 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 32 20 29 100 2 3 26 28 1
    1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0702 ordered_query1369 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 20 32 10 100 2 23 12 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1963
    ordered_query2154 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0656 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 32 20 10 202 3 15 13
    18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1975 ordered_query1350 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283
    (by decide +kernel) )) scalar056_05)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
