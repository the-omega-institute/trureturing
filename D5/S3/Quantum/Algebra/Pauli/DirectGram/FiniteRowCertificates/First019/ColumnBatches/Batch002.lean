/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First019/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First019/ColumnBatches/Batch002.coefficient_1109_0959
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Entries019Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1109_0959 :
    rowColumnCheck integerGrams directData pair1109 959 = true :=
  row_decoded_column integerGrams directData pair1109 pair0959 959 pair_query0959.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1109 pair0959 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1109 pair0959 19 26 16 23 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query1109.permutations
    pair_query0959.permutations (row_hnum_of_cached_queries integerGrams directData pair1109 pair0959 1109 959 32 1 13 10 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query1109 pair_query0959 holo_map032 holo_dim1 holo_nums1 entry_holo1_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 16 23 26 128 1 14 5 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query1289 ordered_query1567 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0565 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 23 16 26 160 2 25 24 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query1296 ordered_query1098
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0724 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 16 23 19 160 2 21 20 28 (-1) (-1)
    (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query1758 ordered_query1560 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0608 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 23 16 19 128 1 15 4 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query1765
    ordered_query1091 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0604 (by decide +kernel) )) scalar065_11)

theorem coefficient_1109_1010 :
    rowColumnCheck integerGrams directData pair1109 1010 = true :=
  row_decoded_column integerGrams directData pair1109 pair1010 1010 pair_query1010.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1109 pair1010 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1109 pair1010 19 26 17 24 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1109.permutations
    pair_query1010.permutations (row_hnum_of_cached_queries integerGrams directData pair1109 pair1010 1109 1010 32 1 13 11 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1109
    pair_query1010 holo_map032 holo_dim1 holo_nums1 entry_holo1_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 17 24 26 136 1 34 25 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1290 ordered_query1634 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1385 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    24 17 26 168 2 27 26 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1297 ordered_query1165 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0782 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 17 24 19 168 2 23 22 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query1759 ordered_query1627 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0666 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 26 24 17 19 136 1 35 24 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query1766 ordered_query1158 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1424 (by decide +kernel) )) scalar065_13)

theorem coefficient_1109_1060 :
    rowColumnCheck integerGrams directData pair1109 1060 = true :=
  row_decoded_column integerGrams directData pair1109 pair1060 1060 pair_query1060.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1109 pair1060 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1109 pair1060 19 26 18 25 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1109.permutations
    pair_query1060.permutations (row_hnum_of_cached_queries integerGrams directData pair1109 pair1060 1109 1060 32 1 13 12 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1109
    pair_query1060 holo_map032 holo_dim1 holo_nums1 entry_holo1_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 18 25 26 8 1 34 25 40 1 1 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1291 ordered_query1701 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1385 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    25 18 26 40 2 27 26 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1298 ordered_query1232 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0782 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 18 25 19 40 2 23 22 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query1760 ordered_query1694 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0666 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 26 25 18 19 8 1 35 24 40 1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query1767 ordered_query1225 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1424 (by decide +kernel) )) scalar065_13)

theorem coefficient_1109_1109 :
    rowColumnCheck integerGrams directData pair1109 1109 = true :=
  row_decoded_column integerGrams directData pair1109 pair1109 1109 pair_query1109.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1109 pair1109 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1109
    pair1109 19 26 19 26 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query1109.permutations pair_query1109.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1109 pair1109 1109 1109 32 1 13 13 20 (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query1109 pair_query1109 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 19 26 26 0 0 19 26 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query1292 ordered_query1768 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 26
    19 26 32 1 33 33 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query1299 ordered_query1299 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1353 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 19 26 19 32 1 23 23 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080
    IntegerQuarticData.mixed1 ordered_query1761 ordered_query1761 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0943 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 26 26 19 19 0 0 26 19 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query1768 ordered_query1292 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1761 (by decide +kernel) )) scalar065_14)

theorem coefficient_1109_1157 :
    rowColumnCheck integerGrams directData pair1109 1157 = true :=
  row_decoded_column integerGrams directData pair1109 pair1157 1157 pair_query1157.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1109 pair1157 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1109 pair1157 19 26 20 27 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1109.permutations
    pair_query1157.permutations (row_hnum_of_cached_queries integerGrams directData pair1109 pair1157 1109 1157 32 1 13 14 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1109 pair_query1157 holo_map032 holo_dim1 holo_nums1 entry_holo1_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 20 27 26 132 2 2 12 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1293 ordered_query1835 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 27 20 26 164 3 16 17 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1300 ordered_query1366 mixed_map164
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 20 27 19 164 3 14 15 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1762 ordered_query1828 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 26 27 20 19 132 2 3 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1769 ordered_query1359 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0095 (by decide +kernel) )) scalar065_12)

theorem coefficient_1109_1204 :
    rowColumnCheck integerGrams directData pair1109 1204 = true :=
  row_decoded_column integerGrams directData pair1109 pair1204 1204 pair_query1204.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1109 pair1204 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1109 pair1204 19 26 21 28 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1109.permutations
    pair_query1204.permutations (row_hnum_of_cached_queries integerGrams directData pair1109 pair1204 1109 1204 32 1 13 15 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1109 pair_query1204 holo_map032 holo_dim1 holo_nums1 entry_holo1_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 21 28 26 196 2 2 12 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1294 ordered_query1902 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 28 21 26 228 3 16 17 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1301 ordered_query1433 mixed_map228
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 21 28 19 228 3 14 15 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1763 ordered_query1895 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 26 28 21 19 196 2 3 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1770 ordered_query1426 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0095 (by decide +kernel) )) scalar065_12)

theorem coefficient_1109_1250 :
    rowColumnCheck integerGrams directData pair1109 1250 = true :=
  row_decoded_column integerGrams directData pair1109 pair1250 1250 pair_query1250.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1109 pair1250 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1109 pair1250 19 26 22 29 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1109.permutations
    pair_query1250.permutations (row_hnum_of_cached_queries integerGrams directData pair1109 pair1250 1109 1250 32 1 13 16 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1109 pair_query1250 holo_map032 holo_dim1 holo_nums1 entry_holo1_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 22 29 26 192 2 2 12 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1295 ordered_query1969 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 29 22 26 224 3 16 17 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1302 ordered_query1500 mixed_map224
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 22 29 19 224 3 14 15 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1764 ordered_query1962 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 26 29 22 19 192 2 3 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1771 ordered_query1493 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0095 (by decide +kernel) )) scalar065_12)

theorem coefficient_1109_1822 :
    rowColumnCheck integerGrams directData pair1109 1822 = true :=
  row_decoded_column integerGrams directData pair1109 pair1822 1822 pair_query1822.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1109 pair1822 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1109 pair1822 19 26 37 46 0 0 0 0 0 pair_query1109.permutations pair_query1822.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1109 pair1822 1109 1822 32 1 13 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1109 pair_query1822 holo_map032 holo_dim1 holo_nums1 entry_holo1_0267 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    19 37 46 26 131 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1310 ordered_query3108 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 46 37 26 163 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1319 ordered_query2505 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 37 46 19 163 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1779 ordered_query3101 mixed_map163 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 46 37 19 131 3 5 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1788 ordered_query2498 mixed_map131
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_1109_2003 :
    rowColumnCheck integerGrams directData pair1109 2003 = true :=
  row_decoded_column integerGrams directData pair1109 pair2003 2003 pair_query2003.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1109 pair2003 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1109 pair2003 19 26 44 45 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1109.permutations
    pair_query2003.permutations (row_hnum_of_cached_queries integerGrams directData pair1109 pair2003 1109 2003 32 1 13 17 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1109 pair_query2003 holo_map032 holo_dim1 holo_nums1 entry_holo1_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 44 45 26 129 2 5 15 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1317 ordered_query3041 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0155 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 45 44 26 161 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1318 ordered_query2974
    First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 44 45 19 161 3 5 12 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1786 ordered_query3034 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 45 44 19 129 2 6 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1787
    ordered_query2967 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0182 (by decide +kernel) )) scalar065_12)

theorem coefficient_1109_2077 :
    rowColumnCheck integerGrams directData pair1109 2077 = true :=
  row_decoded_column integerGrams directData pair1109 pair2077 2077 pair_query2077.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1109 pair2077 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1109 pair2077 19 26 47 56 0 0 0 0 0 pair_query1109.permutations pair_query2077.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1109 pair2077 1109 2077 32 1 13 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1109 pair_query2077 holo_map032 holo_dim1 holo_nums1 entry_holo1_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    19 47 56 26 147 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1320 ordered_query3778 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 56 47 26 179 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1329 ordered_query3175 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 47 56 19 179 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1789 ordered_query3771 mixed_map179 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 56 47 19 147 3 5 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1798 ordered_query3168 mixed_map147
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_1109_2188 :
    rowColumnCheck integerGrams directData pair1109 2188 = true :=
  row_decoded_column integerGrams directData pair1109 pair2188 2188 pair_query2188.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1109 pair2188 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1109 pair2188 19 26 54 55 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1109.permutations
    pair_query2188.permutations (row_hnum_of_cached_queries integerGrams directData pair1109 pair2188 1109 2188 32 1 13 18 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1109 pair_query2188 holo_map032 holo_dim1 holo_nums1 entry_holo1_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 54 55 26 145 2 5 15 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1327 ordered_query3711 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0155 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 55 54 26 177 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1328 ordered_query3644
    First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 54 55 19 177 3 5 12 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1796 ordered_query3704 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 55 54 19 145 2 6 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1797
    ordered_query3637 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0182 (by decide +kernel) )) scalar065_12)

theorem coefficient_1109_2232 :
    rowColumnCheck integerGrams directData pair1109 2232 = true :=
  row_decoded_column integerGrams directData pair1109 pair2232 2232 pair_query2232.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1109 pair2232 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1109 pair2232 19 26 57 66 0 0 0 0 0 pair_query1109.permutations pair_query2232.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1109 pair2232 1109 2232 32 1 13 9 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1109 pair_query2232 holo_map032 holo_dim1 holo_nums1 entry_holo1_0269 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    19 57 66 26 146 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1330 ordered_query4448 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 19 66 57 26 178 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1339 ordered_query3845 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 57 66 19 178 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1799 ordered_query4441
    First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 66 57 19 146 3 5 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1808 ordered_query3838 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_1109_2273 :
    rowColumnCheck integerGrams directData pair1109 2273 = true :=
  row_decoded_column integerGrams directData pair1109 pair2273 2273 pair_query2273.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1109 pair2273 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1109 pair2273 19 26 64 65 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1109.permutations
    pair_query2273.permutations (row_hnum_of_cached_queries integerGrams directData pair1109 pair2273 1109 2273 32 1 13 19 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1109 pair_query2273 holo_map032 holo_dim1 holo_nums1 entry_holo1_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 64 65 26 144 2 5 15 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1337 ordered_query4381 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0155 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 65 64 26 176 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1338 ordered_query4314
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 64 65 19 176 3 5 12 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1806 ordered_query4374 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 65 64 19 144 2 6 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1807
    ordered_query4307 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0182 (by decide +kernel) )) scalar065_12)

theorem coefficient_1110_0229 :
    rowColumnCheck integerGrams directData pair1110 229 = true :=
  row_decoded_column integerGrams directData pair1110 pair0229 229 pair_query0229.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1110 pair0229 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1110 pair0229 19 27 3 34 0 0 0 0 0 pair_query1110.permutations pair_query0229.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1110 pair0229 1110 229 164 3 8 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1110 pair_query0229 holo_map164 holo_dim3 holo_nums3 entry_holo3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    3 34 27 2 1 13 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1276 ordered_query2305 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0554 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 34 3 27 166 3 14 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1307 ordered_query0228 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 3 34 19 166 3 11 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1812 ordered_query2297 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0215 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 34 3 19 2 1 24 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1843 ordered_query0220
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0963 (by decide +kernel) )) scalar065_10)

theorem coefficient_1110_0291 :
    rowColumnCheck integerGrams directData pair1110 291 = true :=
  row_decoded_column integerGrams directData pair1110 pair0291 291 pair_query0291.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1110 pair0291 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1110 pair0291 19 27 4 33 0 0 0 0 0 pair_query1110.permutations pair_query0291.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1110 pair0291 1110 291 164 3 8 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1110 pair_query0291 holo_map164 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    4 33 27 134 3 8 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1277 ordered_query2238 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 33 4 27 34 1 23 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1306 ordered_query0295 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0924 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 4 33 19 34 1 14 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1813 ordered_query2230
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0593 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 33 4 19 134 3 15 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1842 ordered_query0287 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0271 (by decide +kernel) )) scalar065_10)

theorem coefficient_1110_0352 :
    rowColumnCheck integerGrams directData pair1110 352 = true :=
  row_decoded_column integerGrams directData pair1110 pair0352 352 pair_query0352.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1110 pair0352 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1110 pair0352 19 27 5 32 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1110.permutations
    pair_query0352.permutations (row_hnum_of_cached_queries integerGrams directData pair1110 pair0352 1110 352 164 3 8 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1110
    pair_query0352 holo_map164 holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 5 32 27 142 3 10 16 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1278 ordered_query2171 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    32 5 27 42 2 23 2 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1305 ordered_query0362 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0646 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 5 32 19 42 2 11 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1814
    ordered_query2163 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0334 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 32 5 19 142 3 15 3 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1841 ordered_query0354 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0273
    (by decide +kernel) )) scalar056_01)

theorem coefficient_1110_0412 :
    rowColumnCheck integerGrams directData pair1110 412 = true :=
  row_decoded_column integerGrams directData pair1110 pair0412 412 pair_query0412.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1110 pair0412 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1110
    pair0412 19 27 6 31 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1110.permutations pair_query0412.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1110 pair0412 1110 412 164 3 8 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1110 pair_query0412
    holo_map164 holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 6 31 27 14 3 10 16 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query1279 ordered_query2104 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    31 6 27 170 2 23 2 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1304 ordered_query0429 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0646 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 6 31 19 170 2 11 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1815
    ordered_query2096 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0334 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 31 6 19 14 3 15 3 18 1 1
    23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1840 ordered_query0421 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0273
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1110_0471 :
    rowColumnCheck integerGrams directData pair1110 471 = true :=
  row_decoded_column integerGrams directData pair1110 pair0471 471 pair_query0471.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1110 pair0471 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1110 pair0471 19 27 7 30 0 0 0 0 0 pair_query1110.permutations pair_query0471.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1110 pair0471 1110 471 164 3 8 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1110 pair_query0471 holo_map164 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    7 30 27 6 2 13 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1280 ordered_query2037 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0388 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 30 7 27 162 2 21 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1303 ordered_query0496 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0590 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 7 30 19 162 2 11 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1816 ordered_query2029 mixed_map162 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0332 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 30 7 19 6 2 21 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1839 ordered_query0488 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0592 (by decide +kernel) )) scalar065_10)

theorem coefficient_1110_0707 :
    rowColumnCheck integerGrams directData pair1110 707 = true :=
  row_decoded_column integerGrams directData pair1110 pair0707 707 pair_query0707.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1110 pair0707 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1110
    pair0707 19 27 11 36 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1110.permutations pair_query0707.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1110 pair0707 1110 707 164 3 8 5 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1110 pair_query0707 holo_map164
    holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 11 36 27 70 2 13 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1284 ordered_query2439 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0391 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 36 11 27 226 3 14 5 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1309 ordered_query0764 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0257
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 11 36 19 226 3 13 17 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1820 ordered_query2431
    mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 36 11 19 70 2 22 4 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1845 ordered_query0756 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0620 (by decide +kernel) )) scalar056_06)

theorem coefficient_1110_0920 :
    rowColumnCheck integerGrams directData pair1110 920 = true :=
  row_decoded_column integerGrams directData pair1110 pair0920 920 pair_query0920.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1110 pair0920 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1110 pair0920 19 27 15 35 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1110.permutations
    pair_query0920.permutations (row_hnum_of_cached_queries integerGrams directData pair1110 pair0920 1110 920 164 3 8 6 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1110
    pair_query0920 holo_map164 holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 15 35 27 66 2 13 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1288 ordered_query2372 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0390 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    35 15 27 230 3 14 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1308 ordered_query1032 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 15 35 19 230 3 12 17 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1824 ordered_query2364 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    35 15 19 66 2 23 4 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1844 ordered_query1024 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0648 (by decide +kernel) )) scalar056_02)

theorem coefficient_1110_1110 :
    rowColumnCheck integerGrams directData pair1110 1110 = true :=
  row_decoded_column integerGrams directData pair1110 pair1110 1110 pair_query1110.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1110 pair1110 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1110
    pair1110 19 27 19 27 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1110.permutations pair_query1110.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1110 pair1110 1110 1110 164 3 8 8 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1110 pair_query1110 holo_map164
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 19 27 27 0 0 19 27 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1292 ordered_query1836 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 27
    19 27 164 3 16 16 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1300 ordered_query1300 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 19 27 19 164 3 15 15 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1828
    ordered_query1828 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 27 19 19 0 0 27 19 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1836 ordered_query1292 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1828 (by decide +kernel) )) scalar056_13)

theorem coefficient_1110_1156 :
    rowColumnCheck integerGrams directData pair1110 1156 = true :=
  row_decoded_column integerGrams directData pair1110 pair1156 1156 pair_query1156.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1110 pair1156 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1110
    pair1156 19 27 20 26 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1110.permutations pair_query1156.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1110 pair1156 1110 1156 164 3 8 7 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1110 pair_query1156
    holo_map164 holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 20 26 27 132 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query1293 ordered_query1769 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 26 20 27 32 1 33 34 40
    (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1299 ordered_query1367 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 20 26 19 32 1 24 23 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1829
    ordered_query1761 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0983 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 26 20 19 132 2 12 11
    28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1835 ordered_query1359 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347
    (by decide +kernel) )) scalar056_07)

theorem coefficient_1111_0230 :
    rowColumnCheck integerGrams directData pair1111 230 = true :=
  row_decoded_column integerGrams directData pair1111 pair0230 230 pair_query0230.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1111 pair0230 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1111 pair0230 19 28 3 35 0 0 0 0 0 pair_query1111.permutations pair_query0230.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1111 pair0230 1111 230 228 3 8 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1111 pair_query0230 holo_map228 holo_dim3 holo_nums3 entry_holo3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    3 35 28 2 1 13 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1276 ordered_query2373 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0555 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 35 3 28 230 3 14 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1308 ordered_query0229 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 3 35 19 230 3 11 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1879 ordered_query2364 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0215 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 35 3 19 2 1 25 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1911 ordered_query0220
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1003 (by decide +kernel) )) scalar065_10)

theorem coefficient_1111_0477 :
    rowColumnCheck integerGrams directData pair1111 477 = true :=
  row_decoded_column integerGrams directData pair1111 pair0477 477 pair_query0477.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1111 pair0477 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1111 pair0477 19 28 7 36 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1111.permutations
    pair_query0477.permutations (row_hnum_of_cached_queries integerGrams directData pair1111 pair0477 1111 477 228 3 8 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1111
    pair_query0477 holo_map228 holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 7 36 28 6 2 13 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1280 ordered_query2440 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0391 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    36 7 28 226 3 14 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1309 ordered_query0497 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 7 36 19 226 3 12 17 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1883 ordered_query2431 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    36 7 19 6 2 22 4 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1912 ordered_query0488 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0620 (by decide +kernel) )) scalar056_02)

theorem coefficient_1111_0533 :
    rowColumnCheck integerGrams directData pair1111 533 = true :=
  row_decoded_column integerGrams directData pair1111 pair0533 533 pair_query0533.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1111 pair0533 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1111 pair0533 19 28 8 33 0 0 0 0 0 pair_query1111.permutations pair_query0533.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1111 pair0533 1111 533 228 3 8 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1111 pair_query0533 holo_map228 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    8 33 28 198 3 8 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1281 ordered_query2239 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 33 8 28 34 1 23 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1306 ordered_query0564 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0925 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 8 33 19 34 1 15 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1884 ordered_query2230
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0633 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 33 8 19 198 3 15 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1909 ordered_query0555 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0271 (by decide +kernel) )) scalar065_10)

theorem coefficient_1111_0590 :
    rowColumnCheck integerGrams directData pair1111 590 = true :=
  row_decoded_column integerGrams directData pair1111 pair0590 590 pair_query0590.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1111 pair0590 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1111 pair0590 19 28 9 32 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1111.permutations
    pair_query0590.permutations (row_hnum_of_cached_queries integerGrams directData pair1111 pair0590 1111 590 228 3 8 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1111
    pair_query0590 holo_map228 holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 9 32 28 206 3 10 16 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1282 ordered_query2172 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    32 9 28 42 2 23 3 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1305 ordered_query0631 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0647 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 9 32 19 42 2 12 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1885
    ordered_query2163 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0362 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 32 9 19 206 3 15 3 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1908 ordered_query0622 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0273
    (by decide +kernel) )) scalar056_01)

theorem coefficient_1111_0646 :
    rowColumnCheck integerGrams directData pair1111 646 = true :=
  row_decoded_column integerGrams directData pair1111 pair0646 646 pair_query0646.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1111 pair0646 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1111
    pair0646 19 28 10 31 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1111.permutations pair_query0646.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1111 pair0646 1111 646 228 3 8 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1111 pair_query0646
    holo_map228 holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 10 31 28 78 3 10 16 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query1283 ordered_query2105 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    31 10 28 170 2 23 3 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1304 ordered_query0698 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0647 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 10 31 19 170 2 12 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1886
    ordered_query2096 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0362 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 31 10 19 78 3 15 3 18 1 1
    23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1907 ordered_query0689 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0273
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1111_0701 :
    rowColumnCheck integerGrams directData pair1111 701 = true :=
  row_decoded_column integerGrams directData pair1111 pair0701 701 pair_query0701.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1111 pair0701 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1111 pair0701 19 28 11 30 0 0 0 0 0 pair_query1111.permutations pair_query0701.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1111 pair0701 1111 701 228 3 8 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1111 pair_query0701 holo_map228 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    11 30 28 70 2 13 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1284 ordered_query2038 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0388 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 30 11 28 162 2 21 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1303 ordered_query0765 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0591 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 11 30 19 162 2 12 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1887 ordered_query2029 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0360 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 30 11 19 70 2 21 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1906
    ordered_query0756 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0592 (by decide +kernel) )) scalar065_10)

theorem coefficient_1111_0919 :
    rowColumnCheck integerGrams directData pair1111 919 = true :=
  row_decoded_column integerGrams directData pair1111 pair0919 919 pair_query0919.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1111 pair0919 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1111
    pair0919 19 28 15 34 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1111.permutations pair_query0919.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1111 pair0919 1111 919 228 3 8 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1111 pair_query0919
    holo_map228 holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 15 34 28 66 2 13 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1288 ordered_query2306 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0391 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    34 15 28 166 3 14 6 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1307 ordered_query1033 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 15 34 19 166 3 12 17 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1891
    ordered_query2297 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 34 15 19 66 2 22 4 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1910 ordered_query1024 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0620
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1111_1111 :
    rowColumnCheck integerGrams directData pair1111 1111 = true :=
  row_decoded_column integerGrams directData pair1111 pair1111 1111 pair_query1111.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1111 pair1111 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1111
    pair1111 19 28 19 28 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1111.permutations pair_query1111.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1111 pair1111 1111 1111 228 3 8 8 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1111 pair_query1111 holo_map228
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 19 28 28 0 0 19 28 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1292 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 28
    19 28 228 3 16 16 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1301 ordered_query1301 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 19 28 19 228 3 15 15 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1895
    ordered_query1895 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 19 19 0 0 28 19 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1904 ordered_query1292 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1895 (by decide +kernel) )) scalar056_13)

theorem coefficient_1111_1202 :
    rowColumnCheck integerGrams directData pair1111 1202 = true :=
  row_decoded_column integerGrams directData pair1111 pair1202 1202 pair_query1202.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1111 pair1202 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1111
    pair1202 19 28 21 26 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1111.permutations pair_query1202.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1111 pair1202 1111 1202 228 3 8 7 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1111 pair_query1202
    holo_map228 holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 21 26 28 196 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query1294 ordered_query1770 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 26 21 28 32 1 33 35 40
    (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1299 ordered_query1435 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 21 26 19 32 1 25 23 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1897
    ordered_query1761 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 26 21 19 196 2 12 11
    28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1902 ordered_query1426 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347
    (by decide +kernel) )) scalar056_07)

theorem coefficient_1112_0231 :
    rowColumnCheck integerGrams directData pair1112 231 = true :=
  row_decoded_column integerGrams directData pair1112 pair0231 231 pair_query0231.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1112 pair0231 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1112 pair0231 19 29 3 36 0 0 0 0 0 pair_query1112.permutations pair_query0231.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1112 pair0231 1112 231 224 3 8 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1112 pair_query0231 holo_map224 holo_dim3 holo_nums3 entry_holo3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    3 36 29 2 1 13 36 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1276 ordered_query2441 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0556 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 36 3 29 226 3 14 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1309 ordered_query0230 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 3 36 19 226 3 11 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1946 ordered_query2431 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0215 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 36 3 19 2 1 26 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1979 ordered_query0220
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1043 (by decide +kernel) )) scalar065_10)

theorem coefficient_1112_0476 :
    rowColumnCheck integerGrams directData pair1112 476 = true :=
  row_decoded_column integerGrams directData pair1112 pair0476 476 pair_query0476.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1112 pair0476 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1112
    pair0476 19 29 7 35 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1112.permutations pair_query0476.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1112 pair0476 1112 476 224 3 8 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1112 pair_query0476
    holo_map224 holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 7 35 29 6 2 13 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1280 ordered_query2374 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0390 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 35 7 29 230 3 14 5 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1308 ordered_query0498 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0257
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 7 35 19 230 3 13 17 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1950 ordered_query2364
    mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 35 7 19 6 2 23 4 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1978 ordered_query0488 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0648 (by decide +kernel) )) scalar056_06)

theorem coefficient_1112_0705 :
    rowColumnCheck integerGrams directData pair1112 705 = true :=
  row_decoded_column integerGrams directData pair1112 pair0705 705 pair_query0705.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1112 pair0705 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1112 pair0705 19 29 11 34 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1112.permutations
    pair_query0705.permutations (row_hnum_of_cached_queries integerGrams directData pair1112 pair0705 1112 705 224 3 8 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1112
    pair_query0705 holo_map224 holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 11 34 29 70 2 13 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1284 ordered_query2307 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0390 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    34 11 29 166 3 14 5 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1307 ordered_query0766 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 11 34 19 166 3 13 17 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1954
    ordered_query2297 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 34 11 19 70 2 23 4 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1977 ordered_query0756 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0648
    (by decide +kernel) )) scalar056_02)

theorem coefficient_1112_0759 :
    rowColumnCheck integerGrams directData pair1112 759 = true :=
  row_decoded_column integerGrams directData pair1112 pair0759 759 pair_query0759.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1112 pair0759 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1112 pair0759 19 29 12 33 0 0 0 0 0 pair_query1112.permutations pair_query0759.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1112 pair0759 1112 759 224 3 8 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1112 pair_query0759 holo_map224 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    12 33 29 194 3 8 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1285 ordered_query2240 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 33 12 29 34 1 23 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1306 ordered_query0833 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0926 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 12 33 19 34 1 16 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1955 ordered_query2230
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0673 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 33 12 19 194 3 15 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1976 ordered_query0823 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0271 (by decide +kernel) )) scalar065_10)

theorem coefficient_1112_0812 :
    rowColumnCheck integerGrams directData pair1112 812 = true :=
  row_decoded_column integerGrams directData pair1112 pair0812 812 pair_query0812.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1112 pair0812 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1112 pair0812 19 29 13 32 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1112.permutations
    pair_query0812.permutations (row_hnum_of_cached_queries integerGrams directData pair1112 pair0812 1112 812 224 3 8 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1112
    pair_query0812 holo_map224 holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 13 32 29 202 3 10 16 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1286 ordered_query2173 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    32 13 29 42 2 23 4 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1305 ordered_query0900 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0648 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 13 32 19 42 2 13 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1956
    ordered_query2163 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0390 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 32 13 19 202 3 15 3 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1975 ordered_query0890 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0273
    (by decide +kernel) )) scalar056_01)

theorem coefficient_1112_0864 :
    rowColumnCheck integerGrams directData pair1112 864 = true :=
  row_decoded_column integerGrams directData pair1112 pair0864 864 pair_query0864.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1112 pair0864 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1112
    pair0864 19 29 14 31 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1112.permutations pair_query0864.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1112 pair0864 1112 864 224 3 8 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1112 pair_query0864
    holo_map224 holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 14 31 29 74 3 10 16 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query1287 ordered_query2106 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    31 14 29 170 2 23 4 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1304 ordered_query0967 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0648 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 14 31 19 170 2 13 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1957
    ordered_query2096 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0390 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 31 14 19 74 3 15 3 18 1 1
    23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1974 ordered_query0957 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0273
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1112_0915 :
    rowColumnCheck integerGrams directData pair1112 915 = true :=
  row_decoded_column integerGrams directData pair1112 pair0915 915 pair_query0915.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1112 pair0915 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1112 pair0915 19 29 15 30 0 0 0 0 0 pair_query1112.permutations pair_query0915.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1112 pair0915 1112 915 224 3 8 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1112 pair_query0915 holo_map224 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    15 30 29 66 2 13 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1288 ordered_query2039 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0388 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 30 15 29 162 2 21 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1303 ordered_query1034 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0592 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 15 30 19 162 2 13 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1958 ordered_query2029 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0388 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 30 15 19 66 2 21 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1973
    ordered_query1024 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0592 (by decide +kernel) )) scalar065_10)

theorem coefficient_1112_1112 :
    rowColumnCheck integerGrams directData pair1112 1112 = true :=
  row_decoded_column integerGrams directData pair1112 pair1112 1112 pair_query1112.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1112 pair1112 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1112
    pair1112 19 29 19 29 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1112.permutations pair_query1112.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1112 pair1112 1112 1112 224 3 8 8 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1112 pair_query1112 holo_map224
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 19 29 29 0 0 19 29 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1292 ordered_query1972 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 29
    19 29 224 3 16 16 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1302 ordered_query1302 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 19 29 19 224 3 15 15 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1962
    ordered_query1962 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 29 19 19 0 0 29 19 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1972 ordered_query1292 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1962 (by decide +kernel) )) scalar056_13)

theorem coefficient_1112_1247 :
    rowColumnCheck integerGrams directData pair1112 1247 = true :=
  row_decoded_column integerGrams directData pair1112 pair1247 1247 pair_query1247.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1112 pair1247 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1112
    pair1247 19 29 22 26 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1112.permutations pair_query1247.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1112 pair1247 1112 1247 224 3 8 7 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1112 pair_query1247
    holo_map224 holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 22 26 29 192 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query1295 ordered_query1771 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 26 22 29 32 1 33 36 40
    (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1299 ordered_query1503 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1356 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 22 26 19 32 1 26 23 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1965
    ordered_query1761 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 26 22 19 192 2 12 11
    28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1969 ordered_query1493 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347
    (by decide +kernel) )) scalar056_07)

theorem coefficient_1113_0026 :
    rowColumnCheck integerGrams directData pair1113 26 = true :=
  row_decoded_column integerGrams directData pair1113 pair0026 26 pair_query0026.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1113 pair0026 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1113 pair0026 19 30 0 26 0 0 0 0 0 pair_query1113.permutations pair_query0026.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1113 pair0026 1113 26 162 2 11 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1113 pair_query0026 holo_map162 holo_dim2 holo_nums2 entry_holo2_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    0 26 30 130 2 17 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1273 ordered_query1772 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0497 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 26 0 30 32 1 33 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1299 ordered_query0030 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 0 26 19 32 1 10 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2010 ordered_query1761
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0423 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 26 0 19 130 2 24 0 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2036 ordered_query0019 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0672 (by decide +kernel) )) scalar065_10)

theorem coefficient_1113_0091 :
    rowColumnCheck integerGrams directData pair1113 91 = true :=
  row_decoded_column integerGrams directData pair1113 pair0091 91 pair_query0091.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1113 pair0091 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1113
    pair0091 19 30 1 25 (-181455657647865285794310501300) 34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165 pair_query1113.permutations pair_query0091.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1113 pair0091 1113 91 162 2 11 9 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query1113 pair_query0091
    holo_map162 holo_dim2 holo_nums2 entry_holo2_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 1 25 30 138 2 19 21 28 (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675
    IntegerQuarticData.mixed2 ordered_query1274 ordered_query1705 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0553 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    25 1 30 40 2 27 1 28 (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query1298 ordered_query0097 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0757 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 1 25 19 40 2 10 22 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730
    IntegerQuarticData.mixed2 ordered_query2011 ordered_query1694 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0302 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 25 1 19 138 2 24 8 28 1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query2035 ordered_query0086 mixed_map138 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0680 (by decide +kernel) )) scalar056_08)

theorem coefficient_1113_0155 :
    rowColumnCheck integerGrams directData pair1113 155 = true :=
  row_decoded_column integerGrams directData pair1113 pair0155 155 pair_query0155.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1113 pair0155 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1113 pair0155 19 30 2 24 181455657647865285794310501300 (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165) pair_query1113.permutations
    pair_query0155.permutations (row_hnum_of_cached_queries integerGrams directData pair1113 pair0155 1113 155 162 2 11 8 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query1113
    pair_query0155 holo_map162 holo_dim2 holo_nums2 entry_holo2_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 2 24 30 10 2 19 21 28 1 1 (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query1275 ordered_query1638 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0553 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    24 2 30 168 2 27 1 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query1297 ordered_query0164 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0757 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 2 24 19 168 2 10 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query2012 ordered_query1627 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0302 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 24 2 19 10 2 24 8 28 1 1 (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query2034 ordered_query0153 mixed_map010 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0680 (by decide +kernel) )) scalar056_03)

theorem coefficient_1113_0218 :
    rowColumnCheck integerGrams directData pair1113 218 = true :=
  row_decoded_column integerGrams directData pair1113 pair0218 218 pair_query0218.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1113 pair0218 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1113 pair0218 19 30 3 23 0 0 0 0 0 pair_query1113.permutations pair_query0218.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1113 pair0218 1113 218 162 2 11 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1113 pair_query0218 holo_map162 holo_dim2 holo_nums2 entry_holo2_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    19 3 23 30 2 1 13 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1276 ordered_query1571 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0540 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 23 3 30 160 2 25 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1296 ordered_query0231 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0701 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 3 23 19 160 2 10 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2013 ordered_query1560
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 23 3 19 2 1 30 3 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2033 ordered_query0220 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1203 (by decide +kernel) )) scalar065_10)

theorem coefficient_1113_0468 :
    rowColumnCheck integerGrams directData pair1113 468 = true :=
  row_decoded_column integerGrams directData pair1113 pair0468 468 pair_query0468.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1113 pair0468 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1113 pair0468 19 30 7 27 0 0 0 0 0 pair_query1113.permutations pair_query0468.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1113 pair0468 1113 468 162 2 11 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1113 pair_query0468 holo_map162 holo_dim2 holo_nums2 entry_holo2_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    19 7 27 30 6 2 13 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1280 ordered_query1839 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0385 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 27 7 30 164 3 16 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1300 ordered_query0499 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 7 27 19 164 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2017 ordered_query1828 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 27 7 19 6 2 24 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2037 ordered_query0488 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0676 (by decide +kernel) )) scalar065_10)

theorem coefficient_1113_0699 :
    rowColumnCheck integerGrams directData pair1113 699 = true :=
  row_decoded_column integerGrams directData pair1113 pair0699 699 pair_query0699.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1113 pair0699 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1113 pair0699 19 30 11 28 0 0 0 0 0 pair_query1113.permutations pair_query0699.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1113 pair0699 1113 699 162 2 11 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1113 pair_query0699 holo_map162 holo_dim2 holo_nums2 entry_holo2_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    19 11 28 30 70 2 13 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1284 ordered_query1906 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0385 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 28 11 30 228 3 16 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1301 ordered_query0767 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 11 28 19 228 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2021 ordered_query1895 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 28 11 19 70 2 24 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2038 ordered_query0756 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0676 (by decide +kernel) )) scalar065_10)

theorem coefficient_1113_0914 :
    rowColumnCheck integerGrams directData pair1113 914 = true :=
  row_decoded_column integerGrams directData pair1113 pair0914 914 pair_query0914.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1113 pair0914 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1113 pair0914 19 30 15 29 0 0 0 0 0 pair_query1113.permutations pair_query0914.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1113 pair0914 1113 914 162 2 11 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1113 pair_query0914 holo_map162 holo_dim2 holo_nums2 entry_holo2_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    19 15 29 30 66 2 13 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1288 ordered_query1973 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0385 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 29 15 30 224 3 16 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1302 ordered_query1035 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 15 29 19 224 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2025 ordered_query1962 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 29 15 19 66 2 24 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2039 ordered_query1024 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0676 (by decide +kernel) )) scalar065_10)

theorem coefficient_1113_0969 :
    rowColumnCheck integerGrams directData pair1113 969 = true :=
  row_decoded_column integerGrams directData pair1113 pair0969 969 pair_query0969.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1113 pair0969 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1113 pair0969 19 30 16 33 (-184442809528552495319483134050) 56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365 pair_query1113.permutations
    pair_query0969.permutations (row_hnum_of_cached_queries integerGrams directData pair1113 pair0969 1113 969 162 2 11 10 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query1113 pair_query0969 holo_map162 holo_dim2 holo_nums2 entry_holo2_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 16 33 30 128 1 14 16 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query1289 ordered_query2241 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0576 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 33 16 30 34 1 23 20 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1306 ordered_query1102
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0940 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 16 33 19 34 1 30 33 40 (-1) (-1)
    (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2026 ordered_query2230 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 33 16 19 128 1 6 4 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query2043
    ordered_query1091 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0244 (by decide +kernel) )) scalar056_09)

theorem coefficient_1113_1018 :
    rowColumnCheck integerGrams directData pair1113 1018 = true :=
  row_decoded_column integerGrams directData pair1113 pair1018 1018 pair_query1018.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1113 pair1018 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1113 pair1018 19 30 17 32 0 0 0 0 0 pair_query1113.permutations pair_query1018.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1113 pair1018 1113 1018 162 2 11 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1113 pair_query1018 holo_map162 holo_dim2 holo_nums2 entry_holo2_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    19 17 32 30 136 1 34 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1290 ordered_query2174 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1376 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 32 17 30 42 2 23 21 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1305 ordered_query1169 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0665 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 17 32 19 42 2 24 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2027 ordered_query2163 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0698 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 32 17 19 136 1 6 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1
    ordered_query2042 ordered_query1158 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0264 (by decide +kernel) )) scalar065_10)

theorem coefficient_1113_1066 :
    rowColumnCheck integerGrams directData pair1113 1066 = true :=
  row_decoded_column integerGrams directData pair1113 pair1066 1066 pair_query1066.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1113 pair1066 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1113 pair1066 19 30 18 31 0 0 0 0 0 pair_query1113.permutations pair_query1066.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1113 pair1066 1113 1066 162 2 11 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1113 pair_query1066 holo_map162 holo_dim2 holo_nums2 entry_holo2_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    19 18 31 30 8 1 34 16 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1291 ordered_query2107 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1376 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 31 18 30 170 2 23 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1304 ordered_query1236 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0665 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 18 31 19 170 2 24 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2028 ordered_query2096 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0698 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 31 18 19 8 1 6 24 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2041
    ordered_query1225 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0264 (by decide +kernel) )) scalar065_10)

theorem coefficient_1113_1113 :
    rowColumnCheck integerGrams directData pair1113 1113 = true :=
  row_decoded_column integerGrams directData pair1113 pair1113 1113 pair_query1113.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1113 pair1113 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1113 pair1113 19 30 19 30 189990869593946265238772052675 (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980) pair_query1113.permutations
    pair_query1113.permutations (row_hnum_of_cached_queries integerGrams directData pair1113 pair1113 1113 1113 162 2 11 11 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2
    pair_query1113 pair_query1113 holo_map162 holo_dim2 holo_nums2 entry_holo2_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 19 30 30 0 0 19 30 67 1 1 (-15543278036608574194811848980)
    (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query1292 ordered_query2040 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1303 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 30 19 30 162 2 21 21 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query1303 ordered_query1303 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0609 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 19 30 19 162 2 24 24 28 (-1) (-1) 63739462047788371925818057320
    63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query2029 ordered_query2029 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0696 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 30 19 19 0 0 30 19 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2040 ordered_query1292
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2029 (by decide +kernel) )) scalar056_14)

theorem coefficient_1113_1905 :
    rowColumnCheck integerGrams directData pair1113 1905 = true :=
  row_decoded_column integerGrams directData pair1113 pair1905 1905 pair_query1905.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1113 pair1905 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1113 pair1905 19 30 40 45 0 0 0 0 0 pair_query1113.permutations pair_query1905.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1113 pair1905 1113 1905 162 2 11 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1113 pair_query1905 holo_map162 holo_dim2 holo_nums2 entry_holo2_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    19 40 45 30 3 2 4 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1313 ordered_query3045 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 45 40 30 161 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1318 ordered_query2710 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 40 45 19 161 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2050 ordered_query3034
    First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 45 40 19 3 2 9 13 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2055 ordered_query2699 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) )) scalar065_10)

theorem coefficient_1113_2130 :
    rowColumnCheck integerGrams directData pair1113 2130 = true :=
  row_decoded_column integerGrams directData pair1113 pair2130 2130 pair_query2130.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1113 pair2130 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1113 pair2130 19 30 50 55 0 0 0 0 0 pair_query1113.permutations pair_query2130.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1113 pair2130 1113 2130 162 2 11 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1113 pair_query2130 holo_map162 holo_dim2 holo_nums2 entry_holo2_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    19 50 55 30 19 2 4 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1323 ordered_query3715 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 55 50 30 177 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1328 ordered_query3380 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 50 55 19 177 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2060 ordered_query3704
    First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 55 50 19 19 2 9 13 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2065 ordered_query3369 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) )) scalar065_10)

theorem coefficient_1113_2255 :
    rowColumnCheck integerGrams directData pair1113 2255 = true :=
  row_decoded_column integerGrams directData pair1113 pair2255 2255 pair_query2255.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1113 pair2255 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1113 pair2255 19 30 60 65 0 0 0 0 0 pair_query1113.permutations pair_query2255.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1113 pair2255 1113 2255 162 2 11 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1113 pair_query2255 holo_map162 holo_dim2 holo_nums2 entry_holo2_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    19 60 65 30 18 2 4 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1333 ordered_query4385 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 65 60 30 176 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1338 ordered_query4050 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 60 65 19 176 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2070 ordered_query4374
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 65 60 19 18 2 9 13 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2075 ordered_query4039 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) )) scalar065_10)

theorem coefficient_1114_0025 :
    rowColumnCheck integerGrams directData pair1114 25 = true :=
  row_decoded_column integerGrams directData pair1114 pair0025 25 pair_query0025.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1114 pair0025 23865452385123749400000000000 0 4 ((-43959003320686355992444273920) +
    ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1114 pair0025 19 31 0 25 (-43959003320686355992444273920) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) pair_query1114.permutations
    pair_query0025.permutations (row_hnum_of_cached_queries integerGrams directData pair1114 pair0025 1114 25 170 2 13 0 14 1 1 (-43959003320686355992444273920) (-43959003320686355992444273920) _ _ IntegerQuarticData.holo2 pair_query1114
    pair_query0025 holo_map170 holo_dim2 holo_nums2 entry_holo2_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 0 25 31 130 2 17 22 28 1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query1273 ordered_query1706 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    25 0 31 40 2 27 0 28 (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query1298 ordered_query0031 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0756 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 0 25 19 40 2 17 22 28 1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query2077 ordered_query1694 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0498 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 25 0 19 130 2 27 0 28 (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query2102 ordered_query0019 mixed_map130 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0756 (by decide +kernel) )) scalar056_10)

theorem coefficient_1114_0092 :
    rowColumnCheck integerGrams directData pair1114 92 = true :=
  row_decoded_column integerGrams directData pair1114 pair0092 92 pair_query0092.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1114 pair0092 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1114 pair0092 19 31 1 26 0 0 0 0 0 pair_query1114.permutations pair_query0092.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1114 pair0092 1114 92 170 2 13 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1114 pair_query0092 holo_map170 holo_dim2 holo_nums2 entry_holo2_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    1 26 31 138 2 19 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1274 ordered_query1773 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0555 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 26 1 31 32 1 33 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1299 ordered_query0098 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 1 26 19 32 1 11 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2078 ordered_query1761
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0463 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 26 1 19 138 2 26 8 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2103 ordered_query0086 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0736 (by decide +kernel) )) scalar065_10)

theorem coefficient_1114_0154 :
    rowColumnCheck integerGrams directData pair1114 154 = true :=
  row_decoded_column integerGrams directData pair1114 pair0154 154 pair_query0154.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1114 pair0154 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1114
    pair0154 19 31 2 23 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query1114.permutations pair_query0154.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1114 pair0154 1114 154 170 2 13 1 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query1114 pair_query0154 holo_map170
    holo_dim2 holo_nums2 entry_holo2_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 2 23 31 10 2 19 20 28 1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query1275 ordered_query1572 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0552 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 23 2 31 160 2 25 8 28
    (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1296 ordered_query0165 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0708 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 2 23 19 160 2 19 20 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2079
    ordered_query1560 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0552 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 23 2 19 10 2 25 8 28
    1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2100 ordered_query0153 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0708
    (by decide +kernel) )) scalar056_00)

theorem coefficient_1114_0219 :
    rowColumnCheck integerGrams directData pair1114 219 = true :=
  row_decoded_column integerGrams directData pair1114 pair0219 219 pair_query0219.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1114 pair0219 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1114 pair0219 19 31 3 24 0 0 0 0 0 pair_query1114.permutations pair_query0219.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1114 pair0219 1114 219 170 2 13 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1114 pair_query0219 holo_map170 holo_dim2 holo_nums2 entry_holo2_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    19 3 24 31 2 1 13 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1276 ordered_query1639 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0541 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 24 3 31 168 2 27 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1297 ordered_query0232 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0765 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 3 24 19 168 2 18 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2080 ordered_query1627
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0526 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 24 3 19 2 1 31 3 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2101 ordered_query0220 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1243 (by decide +kernel) )) scalar065_10)

theorem coefficient_1114_0408 :
    rowColumnCheck integerGrams directData pair1114 408 = true :=
  row_decoded_column integerGrams directData pair1114 pair0408 408 pair_query0408.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1114 pair0408 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1114
    pair0408 19 31 6 27 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1114.permutations pair_query0408.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1114 pair0408 1114 408 170 2 13 2 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1114 pair_query0408 holo_map170
    holo_dim2 holo_nums2 entry_holo2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 6 27 31 14 3 10 15 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1279 ordered_query1840 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 27 6 31 164 3 16 3 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1300 ordered_query0433 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0291
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 6 27 19 164 3 10 15 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2083 ordered_query1828
    mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 27 6 19 14 3 16 3 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2104 ordered_query0421 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0291 (by decide +kernel) )) scalar063_01)

theorem coefficient_1114_0643 :
    rowColumnCheck integerGrams directData pair1114 643 = true :=
  row_decoded_column integerGrams directData pair1114 pair0643 643 pair_query0643.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1114 pair0643 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1114
    pair0643 19 31 10 28 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1114.permutations pair_query0643.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1114 pair0643 1114 643 170 2 13 3 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1114 pair_query0643 holo_map170
    holo_dim2 holo_nums2 entry_holo2_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 10 28 31 78 3 10 15 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1283 ordered_query1907 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 28 10 31 228 3 16 3 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1301 ordered_query0701 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0291
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 10 28 19 228 3 10 15 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2087 ordered_query1895
    mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 28 10 19 78 3 16 3 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2105 ordered_query0689 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0291 (by decide +kernel) )) scalar063_01)

theorem coefficient_1114_0862 :
    rowColumnCheck integerGrams directData pair1114 862 = true :=
  row_decoded_column integerGrams directData pair1114 pair0862 862 pair_query0862.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1114 pair0862 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1114
    pair0862 19 31 14 29 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1114.permutations pair_query0862.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1114 pair0862 1114 862 170 2 13 4 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1114 pair_query0862 holo_map170
    holo_dim2 holo_nums2 entry_holo2_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 14 29 31 74 3 10 15 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1287 ordered_query1974 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 29 14 31 224 3 16 3 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1302 ordered_query0969 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0291
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 14 29 19 224 3 10 15 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2091 ordered_query1962
    mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 29 14 19 74 3 16 3 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2106 ordered_query0957 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0291 (by decide +kernel) )) scalar063_01)

theorem coefficient_1114_0968 :
    rowColumnCheck integerGrams directData pair1114 968 = true :=
  row_decoded_column integerGrams directData pair1114 pair0968 968 pair_query0968.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1114 pair0968 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1114 pair0968 19 31 16 32 0 0 0 0 0 pair_query1114.permutations pair_query0968.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1114 pair0968 1114 968 170 2 13 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1114 pair_query0968 holo_map170 holo_dim2 holo_nums2 entry_holo2_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    19 16 32 31 128 1 14 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1289 ordered_query2175 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0586 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 32 16 31 42 2 23 20 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1305 ordered_query1103 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0664 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 16 32 19 42 2 25 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2093 ordered_query2163 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0726 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 32 16 19 128 1 36 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1
    ordered_query2109 ordered_query1091 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1444 (by decide +kernel) )) scalar065_10)

theorem coefficient_1114_1019 :
    rowColumnCheck integerGrams directData pair1114 1019 = true :=
  row_decoded_column integerGrams directData pair1114 pair1019 1019 pair_query1019.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1114 pair1019 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1114 pair1019 19 31 17 33 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query1114.permutations
    pair_query1019.permutations (row_hnum_of_cached_queries integerGrams directData pair1114 pair1019 1114 1019 170 2 13 12 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query1114
    pair_query1019 holo_map170 holo_dim2 holo_nums2 entry_holo2_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 17 33 31 136 1 34 36 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1290 ordered_query2242 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1396 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 33 17 31 34 1 23 21 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1306 ordered_query1170
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0941 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 17 33 19 34 1 31 33 40 (-1) (-1)
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2094 ordered_query2230 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 33 17 19 136 1 26 24 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2110
    ordered_query1158 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1064 (by decide +kernel) )) scalar056_11)

theorem coefficient_1114_1065 :
    rowColumnCheck integerGrams directData pair1114 1065 = true :=
  row_decoded_column integerGrams directData pair1114 pair1065 1065 pair_query1065.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1114 pair1065 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1114 pair1065 19 31 18 30 0 0 0 0 0 pair_query1114.permutations pair_query1065.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1114 pair1065 1114 1065 170 2 13 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1114 pair_query1065 holo_map170 holo_dim2 holo_nums2 entry_holo2_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    19 18 30 31 8 1 34 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1291 ordered_query2041 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1366 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 30 18 31 162 2 21 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1303 ordered_query1237 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0610 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 18 30 19 162 2 27 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2095 ordered_query2029 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0780 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 30 18 19 8 1 16 24 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2107
    ordered_query1225 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0664 (by decide +kernel) )) scalar065_10)

theorem coefficient_1114_1114 :
    rowColumnCheck integerGrams directData pair1114 1114 = true :=
  row_decoded_column integerGrams directData pair1114 pair1114 1114 pair_query1114.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1114 pair1114 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1114
    pair1114 19 31 19 31 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query1114.permutations pair_query1114.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1114 pair1114 1114 1114 170 2 13 13 14 1 1 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query1114 pair_query1114 holo_map170
    holo_dim2 holo_nums2 entry_holo2_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 19 31 31 0 0 19 31 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query1292 ordered_query2108 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 31
    19 31 170 2 23 23 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query1304 ordered_query1304 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0667 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 19 31 19 170 2 26 26 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query2096
    ordered_query2096 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0754 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 19 19 0 0 31 19 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query2108 ordered_query1292 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2096 (by decide +kernel) )) scalar056_15)

theorem coefficient_1114_1878 :
    rowColumnCheck integerGrams directData pair1114 1878 = true :=
  row_decoded_column integerGrams directData pair1114 pair1878 1878 pair_query1878.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1114 pair1878 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1114
    pair1878 19 31 39 45 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1114.permutations pair_query1878.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1114 pair1878 1114 1878 170 2 13 5 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1114 pair_query1878 holo_map170
    holo_dim2 holo_nums2 entry_holo2_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 39 45 31 11 3 4 12 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1312 ordered_query3046 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 45 39 31 161 3 6 9 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1318 ordered_query2644 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 39 45 19 161 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2116
    ordered_query3034 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 45 39 19 11 3 6 9 18
    1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2122 ordered_query2632 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1114_2113 :
    rowColumnCheck integerGrams directData pair1114 2113 = true :=
  row_decoded_column integerGrams directData pair1114 pair2113 2113 pair_query2113.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1114 pair2113 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1114
    pair2113 19 31 49 55 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1114.permutations pair_query2113.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1114 pair2113 1114 2113 170 2 13 6 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1114 pair_query2113 holo_map170
    holo_dim2 holo_nums2 entry_holo2_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 49 55 31 27 3 4 12 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1322 ordered_query3716 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 55 49 31 177 3 6 9 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1328 ordered_query3314 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 49 55 19 177 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2126
    ordered_query3704 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 55 49 19 27 3 6 9 18
    1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2132 ordered_query3302 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1114_2248 :
    rowColumnCheck integerGrams directData pair1114 2248 = true :=
  row_decoded_column integerGrams directData pair1114 pair2248 2248 pair_query2248.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1114 pair2248 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1114
    pair2248 19 31 59 65 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1114.permutations pair_query2248.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1114 pair2248 1114 2248 170 2 13 7 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1114 pair_query2248 holo_map170
    holo_dim2 holo_nums2 entry_holo2_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 59 65 31 26 3 4 12 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1332 ordered_query4386 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 65
    59 31 176 3 6 9 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1338 ordered_query3984 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 59 65 19 176 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920
    IntegerQuarticData.mixed3 ordered_query2136 ordered_query4374 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 65 59 19 26 3 6 9 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2142 ordered_query3972 First066Data.first066_mixed_map026
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) )) scalar063_01)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
