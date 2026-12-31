/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/ColumnBatches/Batch001.coefficient_0327_0264
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Entries005Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Entries005Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0327_0264 :
    rowColumnCheck integerGrams directData pair0327 264 = true :=
  row_decoded_column integerGrams directData pair0327 pair0264 264 pair_query0264.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair0264 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0327 pair0264 5 7 4 6 0 0 0 0 0 pair_query0327.permutations pair_query0264.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0327 pair0264 327 264 136 1 11 1 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0327 pair_query0264 holo_map136 holo_dim1 holo_nums1 entry_holo1_0221 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    4 6 7 8 1 11 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0339 ordered_query0409 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0461 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 6 4 7 128 1 31 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0341 ordered_query0275 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1241 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 7 4 6 5 128 1 11 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0473 ordered_query0407 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0461 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 6 4 5 8 1 31 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0475 ordered_query0273 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1241 (by decide +kernel) )) scalar065_10)

theorem coefficient_0327_0327 :
    rowColumnCheck integerGrams directData pair0327 327 = true :=
  row_decoded_column integerGrams directData pair0327 pair0327 327 pair_query0327.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair0327 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0327
    pair0327 5 7 5 7 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query0327.permutations pair_query0327.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0327 pair0327 327 327 136 1 11 11 20 (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query0327 pair_query0327 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 7 7 0 0 5 7 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query0340 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0342 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 7 5
    7 136 1 21 21 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query0342 ordered_query0342 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0861 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 5 7 5 136 1 31 31 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query0474
    ordered_query0474 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 5 5 0 0 7 5 67 1 1
    21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query0476 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_0474 (by decide +kernel) )) scalar065_14)

theorem coefficient_0327_0510 :
    rowColumnCheck integerGrams directData pair0327 510 = true :=
  row_decoded_column integerGrams directData pair0327 pair0510 510 pair_query0510.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair0510 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0327 pair0510 5 7 8 10 0 0 0 0 0 pair_query0327.permutations pair_query0510.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0327 pair0510 327 510 136 1 11 2 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0327 pair_query0510 holo_map136 holo_dim1 holo_nums1 entry_holo1_0222 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    8 10 7 72 2 25 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0343 ordered_query0677 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0722 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 10 8 7 192 2 27 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0345 ordered_query0543 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0776 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 8 10 5 192 2 25 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0477 ordered_query0675 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0722 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 10 8 5 72 2 27 20 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0479 ordered_query0541
    mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0776 (by decide +kernel) )) scalar065_10)

theorem coefficient_0327_0569 :
    rowColumnCheck integerGrams directData pair0327 569 = true :=
  row_decoded_column integerGrams directData pair0327 pair0569 569 pair_query0569.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair0569 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0327 pair0569 5 7 9 11 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query0327.permutations
    pair_query0569.permutations (row_hnum_of_cached_queries integerGrams directData pair0327 pair0569 327 569 136 1 11 12 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query0327
    pair_query0569 holo_map136 holo_dim1 holo_nums1 entry_holo1_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 9 11 7 64 1 31 23 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query0344 ordered_query0744 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    11 9 7 200 2 26 22 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0346 ordered_query0610 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0750 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 9 11 5 200 2 27 23 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0478
    ordered_query0742 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0779 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 11 9 5 64 1 33 21 40 (-1) (-1)
    22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query0480 ordered_query0608 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1341
    (by decide +kernel) )) scalar065_13)

theorem coefficient_0327_0740 :
    rowColumnCheck integerGrams directData pair0327 740 = true :=
  row_decoded_column integerGrams directData pair0327 pair0740 740 pair_query0740.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair0740 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0327 pair0740 5 7 12 14 0 0 0 0 0 pair_query0327.permutations pair_query0740.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0327 pair0740 327 740 136 1 11 3 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0327 pair_query0740 holo_map136 holo_dim1 holo_nums1 entry_holo1_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    12 14 7 76 2 21 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0347 ordered_query0945 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0614 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 14 12 7 196 2 23 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0349 ordered_query0811 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0668 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 12 14 5 196 2 21 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0481 ordered_query0943 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0614 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 14 12 5 76 2 23 24 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0483 ordered_query0809
    mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0668 (by decide +kernel) )) scalar065_10)

theorem coefficient_0327_0795 :
    rowColumnCheck integerGrams directData pair0327 795 = true :=
  row_decoded_column integerGrams directData pair0327 pair0795 795 pair_query0795.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair0795 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0327 pair0795 5 7 13 15 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query0327.permutations
    pair_query0795.permutations (row_hnum_of_cached_queries integerGrams directData pair0327 pair0795 327 795 136 1 11 13 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query0327
    pair_query0795 holo_map136 holo_dim1 holo_nums1 entry_holo1_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 13 15 7 68 1 21 33 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query0348 ordered_query1012 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0873 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    15 13 7 204 2 22 26 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0350 ordered_query0878 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0642 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 13 15 5 204 2 23 27 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0482
    ordered_query1010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0671 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 15 13 5 68 1 23 31 40 (-1) (-1)
    22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query0484 ordered_query0876 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0951
    (by decide +kernel) )) scalar065_13)

theorem coefficient_0327_0954 :
    rowColumnCheck integerGrams directData pair0327 954 = true :=
  row_decoded_column integerGrams directData pair0327 pair0954 954 pair_query0954.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair0954 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0327 pair0954 5 7 16 18 0 0 0 0 0 pair_query0327.permutations pair_query0954.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0327 pair0954 327 954 136 1 11 4 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0327 pair_query0954 holo_map136 holo_dim1 holo_nums1 entry_holo1_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    16 18 7 14 3 2 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0351 ordered_query1213 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 18 16 7 134 3 4 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0353 ordered_query1079 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 16 18 5 134 3 2 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0485 ordered_query1211 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 18 16 5 14 3 4 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0487 ordered_query1077 mixed_map014
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) )) scalar065_10)

theorem coefficient_0327_1005 :
    rowColumnCheck integerGrams directData pair0327 1005 = true :=
  row_decoded_column integerGrams directData pair0327 pair1005 1005 pair_query1005.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair1005 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0327 pair1005 5 7 17 19 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0327.permutations
    pair_query1005.permutations (row_hnum_of_cached_queries integerGrams directData pair0327 pair1005 327 1005 136 1 11 14 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0327 pair_query1005 holo_map136 holo_dim1 holo_nums1 entry_holo1_0234 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 17 19 7 6 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0352 ordered_query1280 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 19 17 7 142 3 3 9 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0354 ordered_query1146 mixed_map142
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 17 19 5 142 3 4 10 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0486 ordered_query1278 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0082 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 19 17 5 6 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0488 ordered_query1144 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_0327_1290 :
    rowColumnCheck integerGrams directData pair0327 1290 = true :=
  row_decoded_column integerGrams directData pair0327 pair1290 1290 pair_query1290.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair1290 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0327 pair1290 5 7 23 25 0 0 0 0 0 pair_query0327.permutations pair_query1290.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0327 pair1290 327 1290 136 1 11 5 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0327 pair_query1290 holo_map136 holo_dim1 holo_nums1 entry_holo1_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    23 25 7 46 3 2 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0358 ordered_query1682 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 25 23 7 166 3 4 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0360 ordered_query1548 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 23 25 5 166 3 2 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0492 ordered_query1680 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 25 23 5 46 3 4 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0494 ordered_query1546 mixed_map046
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) )) scalar065_10)

theorem coefficient_0327_1334 :
    rowColumnCheck integerGrams directData pair0327 1334 = true :=
  row_decoded_column integerGrams directData pair0327 pair1334 1334 pair_query1334.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair1334 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0327 pair1334 5 7 24 26 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0327.permutations
    pair_query1334.permutations (row_hnum_of_cached_queries integerGrams directData pair0327 pair1334 327 1334 136 1 11 15 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0327 pair_query1334 holo_map136 holo_dim1 holo_nums1 entry_holo1_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 24 26 7 38 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0359 ordered_query1749 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 26 24 7 174 3 3 9 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0361 ordered_query1615 mixed_map174
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 24 26 5 174 3 4 10 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0493 ordered_query1747 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0082 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 26 24 5 38 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0495 ordered_query1613 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_0327_1577 :
    rowColumnCheck integerGrams directData pair0327 1577 = true :=
  row_decoded_column integerGrams directData pair0327 pair1577 1577 pair_query1577.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair1577 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0327 pair1577 5 7 30 32 0 0 0 0 0 pair_query0327.permutations pair_query1577.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0327 pair1577 327 1577 136 1 11 6 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0327 pair_query1577 holo_map136 holo_dim1 holo_nums1 entry_holo1_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    30 32 7 44 3 2 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0365 ordered_query2151 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 32 30 7 164 3 4 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0367 ordered_query2017 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 30 32 5 164 3 2 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0499 ordered_query2149 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 32 30 5 44 3 4 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0501 ordered_query2015 mixed_map044
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) )) scalar065_10)

theorem coefficient_0327_1614 :
    rowColumnCheck integerGrams directData pair0327 1614 = true :=
  row_decoded_column integerGrams directData pair0327 pair1614 1614 pair_query1614.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair1614 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0327 pair1614 5 7 31 33 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0327.permutations
    pair_query1614.permutations (row_hnum_of_cached_queries integerGrams directData pair0327 pair1614 327 1614 136 1 11 16 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0327 pair_query1614 holo_map136 holo_dim1 holo_nums1 entry_holo1_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 31 33 7 36 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0366 ordered_query2218 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 33 31 7 172 3 3 9 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0368 ordered_query2084 mixed_map172
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 31 33 5 172 3 4 10 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0500 ordered_query2216 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0082 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 33 31 5 36 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0502 ordered_query2082
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_0327_1815 :
    rowColumnCheck integerGrams directData pair0327 1815 = true :=
  row_decoded_column integerGrams directData pair0327 pair1815 1815 pair_query1815.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair1815 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0327 pair1815 5 7 37 39 0 0 0 0 0 pair_query0327.permutations pair_query1815.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0327 pair1815 327 1815 136 1 11 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0327 pair_query1815 holo_map136 holo_dim1 holo_nums1 entry_holo1_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    37 39 7 13 3 2 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0372 ordered_query2620 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 39 37 7 133 3 4 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0374 ordered_query2486 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 37 39 5 133 3 2 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0506 ordered_query2618 mixed_map133 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 39 37 5 13 3 4 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0508 ordered_query2484 mixed_map013
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) )) scalar065_10)

theorem coefficient_0327_1845 :
    rowColumnCheck integerGrams directData pair0327 1845 = true :=
  row_decoded_column integerGrams directData pair0327 pair1845 1845 pair_query1845.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair1845 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0327 pair1845 5 7 38 40 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0327.permutations
    pair_query1845.permutations (row_hnum_of_cached_queries integerGrams directData pair0327 pair1845 327 1845 136 1 11 17 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0327 pair_query1845 holo_map136 holo_dim1 holo_nums1 entry_holo1_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 38 40 7 5 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0373 ordered_query2687 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 40 38 7 141 3 3 9 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0375 ordered_query2553 mixed_map141
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 38 40 5 141 3 4 10 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0507 ordered_query2685 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0082 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 40 38 5 5 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0509 ordered_query2551 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_0327_2070 :
    rowColumnCheck integerGrams directData pair0327 2070 = true :=
  row_decoded_column integerGrams directData pair0327 pair2070 2070 pair_query2070.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair2070 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0327 pair2070 5 7 47 49 0 0 0 0 0 pair_query0327.permutations pair_query2070.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0327 pair2070 327 2070 136 1 11 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0327 pair_query2070 holo_map136 holo_dim1 holo_nums1 entry_holo1_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    47 49 7 29 3 2 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0382 ordered_query3290 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 49 47 7 149 3 4 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0384 ordered_query3156 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 47 49 5 149 3 2 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0516 ordered_query3288 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 49 47 5 29 3 4 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0518 ordered_query3154 mixed_map029
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) )) scalar065_10)

theorem coefficient_0327_2090 :
    rowColumnCheck integerGrams directData pair0327 2090 = true :=
  row_decoded_column integerGrams directData pair0327 pair2090 2090 pair_query2090.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair2090 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0327 pair2090 5 7 48 50 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0327.permutations
    pair_query2090.permutations (row_hnum_of_cached_queries integerGrams directData pair0327 pair2090 327 2090 136 1 11 18 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0327 pair_query2090 holo_map136 holo_dim1 holo_nums1 entry_holo1_0238 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 48 50 7 21 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0383 ordered_query3357 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 50 48 7 157 3 3 9 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0385 ordered_query3223 mixed_map157
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 48 50 5 157 3 4 10 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0517 ordered_query3355 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0082 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 50 48 5 21 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0519 ordered_query3221 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_0327_2225 :
    rowColumnCheck integerGrams directData pair0327 2225 = true :=
  row_decoded_column integerGrams directData pair0327 pair2225 2225 pair_query2225.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair2225 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0327 pair2225 5 7 57 59 0 0 0 0 0 pair_query0327.permutations pair_query2225.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0327 pair2225 327 2225 136 1 11 9 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0327 pair_query2225 holo_map136 holo_dim1 holo_nums1 entry_holo1_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    57 59 7 28 3 2 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0392 ordered_query3960 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 59 57 7 148 3 4 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0394 ordered_query3826 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 57 59 5 148 3 2 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0526 ordered_query3958 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 59 57 5 28 3 4 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0528 ordered_query3824 mixed_map028
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) )) scalar065_10)

theorem coefficient_0327_2235 :
    rowColumnCheck integerGrams directData pair0327 2235 = true :=
  row_decoded_column integerGrams directData pair0327 pair2235 2235 pair_query2235.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair2235 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0327 pair2235 5 7 58 60 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0327.permutations
    pair_query2235.permutations (row_hnum_of_cached_queries integerGrams directData pair0327 pair2235 327 2235 136 1 11 19 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0327 pair_query2235 holo_map136 holo_dim1 holo_nums1 entry_holo1_0239 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 58 60 7 20 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0393 ordered_query4027 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 60 58 7 156 3 3 9 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0395 ordered_query3893 mixed_map156
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 58 60 5 156 3 4 10 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0527 ordered_query4025 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0082 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 60 58 5 20 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0529 ordered_query3891
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_0328_0013 :
    rowColumnCheck integerGrams directData pair0328 13 = true :=
  row_decoded_column integerGrams directData pair0328 pair0013 13 pair_query0013.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair0013 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0328 pair0013 5 8 0 13 0 0 0 0 0 pair_query0328.permutations pair_query0013.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0328 pair0013 328 13 72 2 10 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0328 pair_query0013 holo_map072 holo_dim2 holo_nums2 entry_holo2_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 0
    13 8 12 2 17 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0335 ordered_query0879 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0501 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 13 0 8 68 1 21 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0348 ordered_query0008 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0840 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 8 0 13 5 68 1 10 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0536 ordered_query0876 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0431 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 13 0 5 12 2 20 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0549 ordered_query0005 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0560 (by decide +kernel) )) scalar065_10)

theorem coefficient_0328_0078 :
    rowColumnCheck integerGrams directData pair0328 78 = true :=
  row_decoded_column integerGrams directData pair0328 pair0078 78 pair_query0078.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair0078 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0328 pair0078 5 8 1 12 0 0 0 0 0 pair_query0328.permutations pair_query0078.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0328 pair0078 328 78 72 2 10 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0328 pair_query0078 holo_map072 holo_dim2 holo_nums2 entry_holo2_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1
    12 8 4 1 11 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0336 ordered_query0812 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0470 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 12 1 8 76 2 21 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0347 ordered_query0075 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0589 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 8 1 12 5 76 2 10 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0537 ordered_query0809 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 12 1 5 4 1 20 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0548 ordered_query0072 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0801 (by decide +kernel) )) scalar065_10)

theorem coefficient_0328_0146 :
    rowColumnCheck integerGrams directData pair0328 146 = true :=
  row_decoded_column integerGrams directData pair0328 pair0146 146 pair_query0146.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair0146 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0328 pair0146 5 8 2 15 181455657647865285794310501300 (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165) pair_query0328.permutations
    pair_query0146.permutations (row_hnum_of_cached_queries integerGrams directData pair0328 pair0146 328 146 72 2 10 8 14 (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0328
    pair_query0146 holo_map072 holo_dim2 holo_nums2 entry_holo2_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 2 15 8 132 2 19 25 28 (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query0337 ordered_query1013 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0557 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    15 2 8 204 2 22 1 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0350 ordered_query0142 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0617 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 2 15 5 204 2 10 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0538
    ordered_query1010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 15 2 5 132 2 20 8 28 1 (-1)
    34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0551 ordered_query0139 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0568
    (by decide +kernel) )) scalar056_03)

theorem coefficient_0328_0209 :
    rowColumnCheck integerGrams directData pair0328 209 = true :=
  row_decoded_column integerGrams directData pair0328 pair0209 209 pair_query0209.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair0209 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0328
    pair0209 5 8 3 14 (-181455657647865285794310501300) 34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165 pair_query0328.permutations pair_query0209.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0328 pair0209 328 209 72 2 10 9 14 (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0328 pair_query0209 holo_map072
    holo_dim2 holo_nums2 entry_holo2_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 3 14 8 140 2 18 25 28 (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
    ordered_query0338 ordered_query0946 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0529 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 14 3 8 196 2 23 1 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0349 ordered_query0209 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0645
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 3 14 5 196 2 10 26 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0539 ordered_query0943 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 14 3 5 140 2 20 9 28 1 (-1) (-34243527198477718498674462165)
    34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0550 ordered_query0206 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0569 (by decide +kernel) )) scalar056_08)

theorem coefficient_0328_0267 :
    rowColumnCheck integerGrams directData pair0328 267 = true :=
  row_decoded_column integerGrams directData pair0328 pair0267 267 pair_query0267.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair0267 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0328 pair0267 5 8 4 9 (-184442809528552495319483134050) 56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365 pair_query0328.permutations
    pair_query0267.permutations (row_hnum_of_cached_queries integerGrams directData pair0328 pair0267 328 267 72 2 10 11 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0328 pair_query0267 holo_map072 holo_dim2 holo_nums2 entry_holo2_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 4 9 8 8 1 11 12 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query0339 ordered_query0611 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0452 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 9 4 8 64 1 31 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0344 ordered_query0276 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 4 9 5 64 1 20 21 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0540 ordered_query0608 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0821 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 9 4 5 8 1 2 1 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0545 ordered_query0273 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0081 (by decide +kernel) )) scalar056_09)

theorem coefficient_0328_0328 :
    rowColumnCheck integerGrams directData pair0328 328 = true :=
  row_decoded_column integerGrams directData pair0328 pair0328 328 pair_query0328.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair0328 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0328 pair0328 5 8 5 8 189990869593946265238772052675 (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980) pair_query0328.permutations
    pair_query0328.permutations (row_hnum_of_cached_queries integerGrams directData pair0328 pair0328 328 328 72 2 10 10 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0328
    pair_query0328 holo_map072 holo_dim2 holo_nums2 entry_holo2_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 8 8 0 0 5 8 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0340 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0343 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 8 5 8 72 2 25 25 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query0343 ordered_query0343 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0725 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 5 8 5 72 2 20 20 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320
    IntegerQuarticData.mixed2 ordered_query0541 ordered_query0541 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0580 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    8 5 5 0 0 8 5 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query0544 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0541 (by decide +kernel) )) scalar056_14)

theorem coefficient_0328_0392 :
    rowColumnCheck integerGrams directData pair0328 392 = true :=
  row_decoded_column integerGrams directData pair0328 pair0392 392 pair_query0392.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair0392 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0328 pair0392 5 8 6 11 0 0 0 0 0 pair_query0328.permutations pair_query0392.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0328 pair0392 328 392 72 2 10 13 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0328 pair_query0392 holo_map072 holo_dim2 holo_nums2 entry_holo2_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    5 6 11 8 128 1 31 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0341 ordered_query0745 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1252 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 11 6 8 200 2 26 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0346 ordered_query0410 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0753 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 6 11 5 200 2 20 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0542 ordered_query0742 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0583 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11 6 5 128 1 2 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0547 ordered_query0407 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0328_0451 :
    rowColumnCheck integerGrams directData pair0328 451 = true :=
  row_decoded_column integerGrams directData pair0328 pair0451 451 pair_query0451.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair0451 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0328 pair0451 5 8 7 10 0 0 0 0 0 pair_query0328.permutations pair_query0451.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0328 pair0451 328 451 72 2 10 12 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0328 pair_query0451 holo_map072 holo_dim2 holo_nums2 entry_holo2_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    5 7 10 8 136 1 21 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0342 ordered_query0678 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0852 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 10 7 8 192 2 27 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0345 ordered_query0477 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0781 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 7 10 5 192 2 20 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0543 ordered_query0675 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0582 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10 7 5 136 1 2 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0546 ordered_query0474 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0111 (by decide +kernel) )) scalar065_10)

theorem coefficient_0328_1008 :
    rowColumnCheck integerGrams directData pair0328 1008 = true :=
  row_decoded_column integerGrams directData pair0328 pair1008 1008 pair_query1008.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair1008 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0328 pair1008 5 8 17 22 0 0 0 0 0 pair_query0328.permutations pair_query1008.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0328 pair1008 328 1008 72 2 10 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0328 pair_query1008 holo_map072 holo_dim2 holo_nums2 entry_holo2_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    17 22 8 6 2 2 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0352 ordered_query1482 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 22 17 8 78 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0357 ordered_query1147 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 17 22 5 78 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0553 ordered_query1479 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 22 17 5 6 2 8 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0558 ordered_query1144 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )) scalar065_10)

theorem coefficient_0328_1337 :
    rowColumnCheck integerGrams directData pair0328 1337 = true :=
  row_decoded_column integerGrams directData pair0328 pair1337 1337 pair_query1337.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair1337 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0328 pair1337 5 8 24 29 0 0 0 0 0 pair_query0328.permutations pair_query1337.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0328 pair1337 328 1337 72 2 10 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0328 pair_query1337 holo_map072 holo_dim2 holo_nums2 entry_holo2_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    24 29 8 38 2 2 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0359 ordered_query1951 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 29 24 8 110 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0364 ordered_query1616 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 24 29 5 110 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0560 ordered_query1948 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 29 24 5 38 2 8 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0565 ordered_query1613 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )) scalar065_10)

theorem coefficient_0328_1617 :
    rowColumnCheck integerGrams directData pair0328 1617 = true :=
  row_decoded_column integerGrams directData pair0328 pair1617 1617 pair_query1617.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair1617 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0328 pair1617 5 8 31 36 0 0 0 0 0 pair_query0328.permutations pair_query1617.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0328 pair1617 328 1617 72 2 10 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0328 pair_query1617 holo_map072 holo_dim2 holo_nums2 entry_holo2_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    31 36 8 36 2 2 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0366 ordered_query2420 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 36 31 8 108 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0371 ordered_query2085 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 31 36 5 108 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0567 ordered_query2417 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 36 31 5 36 2 8 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0572 ordered_query2082
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )) scalar065_10)

theorem coefficient_0328_1848 :
    rowColumnCheck integerGrams directData pair0328 1848 = true :=
  row_decoded_column integerGrams directData pair0328 pair1848 1848 pair_query1848.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair1848 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0328 pair1848 5 8 38 43 0 0 0 0 0 pair_query0328.permutations pair_query1848.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0328 pair1848 328 1848 72 2 10 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0328 pair_query1848 holo_map072 holo_dim2 holo_nums2 entry_holo2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    38 43 8 5 2 2 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0373 ordered_query2889 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 43 38 8 77 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0378 ordered_query2554 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 38 43 5 77 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0574 ordered_query2886 mixed_map077 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 43 38 5 5 2 8 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0579 ordered_query2551 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )) scalar065_10)

theorem coefficient_0328_2093 :
    rowColumnCheck integerGrams directData pair0328 2093 = true :=
  row_decoded_column integerGrams directData pair0328 pair2093 2093 pair_query2093.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair2093 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0328 pair2093 5 8 48 53 0 0 0 0 0 pair_query0328.permutations pair_query2093.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0328 pair2093 328 2093 72 2 10 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0328 pair_query2093 holo_map072 holo_dim2 holo_nums2 entry_holo2_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    48 53 8 21 2 2 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0383 ordered_query3559 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 53 48 8 93 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0388 ordered_query3224 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 48 53 5 93 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0584 ordered_query3556 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 53 48 5 21 2 8 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0589 ordered_query3221 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )) scalar065_10)

theorem coefficient_0328_2238 :
    rowColumnCheck integerGrams directData pair0328 2238 = true :=
  row_decoded_column integerGrams directData pair0328 pair2238 2238 pair_query2238.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair2238 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0328 pair2238 5 8 58 63 0 0 0 0 0 pair_query0328.permutations pair_query2238.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0328 pair2238 328 2238 72 2 10 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0328 pair_query2238 holo_map072 holo_dim2 holo_nums2 entry_holo2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    58 63 8 20 2 2 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0393 ordered_query4229 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 63 58 8 92 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0398 ordered_query3894 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 58 63 5 92 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0594 ordered_query4226 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 63 58 5 20 2 8 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0599 ordered_query3891
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )) scalar065_10)

theorem coefficient_0329_0012 :
    rowColumnCheck integerGrams directData pair0329 12 = true :=
  row_decoded_column integerGrams directData pair0329 pair0012 12 pair_query0012.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair0012 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0329 pair0012 5 9 0 12 0 0 0 0 0 pair_query0329.permutations pair_query0012.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0329 pair0012 329 12 64 1 11 0 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0329 pair_query0012 holo_map064 holo_dim1 holo_nums1 entry_holo1_0220 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 0
    12 9 12 2 17 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0335 ordered_query0813 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0500 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 12 0 9 76 2 21 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0347 ordered_query0009 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0588 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 9 0 12 5 76 2 17 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0603 ordered_query0809 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0500 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 12 0 5 12 2 21 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0615 ordered_query0005 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0588 (by decide +kernel) )) scalar065_10)

theorem coefficient_0329_0079 :
    rowColumnCheck integerGrams directData pair0329 79 = true :=
  row_decoded_column integerGrams directData pair0329 pair0079 79 pair_query0079.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair0079 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0329 pair0079 5 9 1 13 0 0 0 0 0 pair_query0329.permutations pair_query0079.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0329 pair0079 329 79 64 1 11 1 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0329 pair_query0079 holo_map064 holo_dim1 holo_nums1 entry_holo1_0221 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1
    13 9 4 1 11 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0336 ordered_query0880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0471 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 13 1 9 68 1 21 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0348 ordered_query0076 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0841 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 9 1 13 5 68 1 11 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0604 ordered_query0876 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0471 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 13 1 5 4 1 21 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0616 ordered_query0072 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0841 (by decide +kernel) )) scalar065_10)

theorem coefficient_0329_0145 :
    rowColumnCheck integerGrams directData pair0329 145 = true :=
  row_decoded_column integerGrams directData pair0329 pair0145 145 pair_query0145.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair0145 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0329 pair0145 5 9 2 14 0 0 0 0 0 pair_query0329.permutations pair_query0145.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0329 pair0145 329 145 64 1 11 2 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0329 pair_query0145 holo_map064 holo_dim1 holo_nums1 entry_holo1_0222 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 2
    14 9 132 2 19 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0337 ordered_query0947 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0558 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 14 2 9 196 2 23 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0349 ordered_query0143 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0652 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 2 14 5 196 2 19 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0605 ordered_query0943 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0558 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 14 2 5 132 2 23 8 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0617 ordered_query0139
    mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0652 (by decide +kernel) )) scalar065_10)

theorem coefficient_0329_0210 :
    rowColumnCheck integerGrams directData pair0329 210 = true :=
  row_decoded_column integerGrams directData pair0329 pair0210 210 pair_query0210.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair0210 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0329 pair0210 5 9 3 15 0 0 0 0 0 pair_query0329.permutations pair_query0210.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0329 pair0210 329 210 64 1 11 3 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0329 pair_query0210 holo_map064 holo_dim1 holo_nums1 entry_holo1_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 3
    15 9 140 2 18 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0338 ordered_query1014 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0531 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 15 3 9 204 2 22 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0350 ordered_query0210 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0625 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 3 15 5 204 2 18 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0606 ordered_query1010 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0531 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 15 3 5 140 2 22 9 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0618 ordered_query0206
    mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0625 (by decide +kernel) )) scalar065_10)

theorem coefficient_0329_0266 :
    rowColumnCheck integerGrams directData pair0329 266 = true :=
  row_decoded_column integerGrams directData pair0329 pair0266 266 pair_query0266.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair0266 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0329 pair0266 5 9 4 8 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0329.permutations
    pair_query0266.permutations (row_hnum_of_cached_queries integerGrams directData pair0329 pair0266 329 266 64 1 11 10 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0329 pair_query0266 holo_map064 holo_dim1 holo_nums1 entry_holo1_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 4 8 9 8 1 11 2 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0339 ordered_query0545 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0442 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 8 4 9 72 2 25 24 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0343 ordered_query0277 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0724 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 4 8 5 72 2 21 20 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0607 ordered_query0541 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0608 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 8 4 5 8 1 12 1 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0611 ordered_query0273 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0481 (by decide +kernel) )) scalar065_11)

theorem coefficient_0329_0329 :
    rowColumnCheck integerGrams directData pair0329 329 = true :=
  row_decoded_column integerGrams directData pair0329 pair0329 329 pair_query0329.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair0329 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0329
    pair0329 5 9 5 9 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query0329.permutations pair_query0329.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0329 pair0329 329 329 64 1 11 11 20 (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query0329 pair_query0329 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 9 9 0 0 5 9 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query0340 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0344 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 9 5
    9 64 1 31 31 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query0344 ordered_query0344 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 5 9 5 64 1 21 21 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query0608
    ordered_query0608 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0861 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 5 5 0 0 9 5 67 1 1
    21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query0612 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_0608 (by decide +kernel) )) scalar065_14)

theorem coefficient_0329_0391 :
    rowColumnCheck integerGrams directData pair0329 391 = true :=
  row_decoded_column integerGrams directData pair0329 pair0391 391 pair_query0391.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair0391 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0329 pair0391 5 9 6 10 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query0329.permutations
    pair_query0391.permutations (row_hnum_of_cached_queries integerGrams directData pair0329 pair0391 329 391 64 1 11 12 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query0329
    pair_query0391 holo_map064 holo_dim1 holo_nums1 entry_holo1_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 6 10 9 128 1 31 22 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query0341 ordered_query0679 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    10 6 9 192 2 27 26 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0345 ordered_query0411 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0782 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 6 10 5 192 2 23 22 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0609
    ordered_query0675 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0666 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 10 6 5 128 1 32 21 40 (-1) (-1)
    22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query0613 ordered_query0407 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1301
    (by decide +kernel) )) scalar065_13)

theorem coefficient_0329_0452 :
    rowColumnCheck integerGrams directData pair0329 452 = true :=
  row_decoded_column integerGrams directData pair0329 pair0452 452 pair_query0452.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair0452 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0329 pair0452 5 9 7 11 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query0329.permutations
    pair_query0452.permutations (row_hnum_of_cached_queries integerGrams directData pair0329 pair0452 329 452 64 1 11 13 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query0329
    pair_query0452 holo_map064 holo_dim1 holo_nums1 entry_holo1_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 7 11 9 136 1 21 32 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query0342 ordered_query0746 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0872 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    11 7 9 200 2 26 27 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0346 ordered_query0478 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0755 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 7 11 5 200 2 22 23 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0610
    ordered_query0742 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0639 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 11 7 5 136 1 22 31 40 (-1) (-1)
    22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query0614 ordered_query0474 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0911
    (by decide +kernel) )) scalar065_13)

theorem coefficient_0329_0958 :
    rowColumnCheck integerGrams directData pair0329 958 = true :=
  row_decoded_column integerGrams directData pair0329 pair0958 958 pair_query0958.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair0958 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0329 pair0958 5 9 16 22 0 0 0 0 0 pair_query0329.permutations pair_query0958.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0329 pair0958 329 958 64 1 11 4 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0329 pair_query0958 holo_map064 holo_dim1 holo_nums1 entry_holo1_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    16 22 9 14 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0351 ordered_query1483 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 22 16 9 78 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0357 ordered_query1081 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 16 22 5 78 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0619 ordered_query1479 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 22 16 5 14 3 5 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0625 ordered_query1077 mixed_map014
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_0329_1151 :
    rowColumnCheck integerGrams directData pair0329 1151 = true :=
  row_decoded_column integerGrams directData pair0329 pair1151 1151 pair_query1151.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair1151 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0329 pair1151 5 9 20 21 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0329.permutations
    pair_query1151.permutations (row_hnum_of_cached_queries integerGrams directData pair0329 pair1151 329 1151 64 1 11 14 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0329 pair_query1151 holo_map064 holo_dim1 holo_nums1 entry_holo1_0234 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 20 21 9 10 2 2 12 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0355 ordered_query1416 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 21 20 9 74 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0356 ordered_query1349 mixed_map074
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 20 21 5 74 3 5 12 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0623 ordered_query1412 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 21 20 5 10 2 3 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0624 ordered_query1345 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0095 (by decide +kernel) )) scalar065_12)

theorem coefficient_0329_1294 :
    rowColumnCheck integerGrams directData pair0329 1294 = true :=
  row_decoded_column integerGrams directData pair0329 pair1294 1294 pair_query1294.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair1294 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0329 pair1294 5 9 23 29 0 0 0 0 0 pair_query0329.permutations pair_query1294.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0329 pair1294 329 1294 64 1 11 5 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0329 pair_query1294 holo_map064 holo_dim1 holo_nums1 entry_holo1_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    23 29 9 46 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0358 ordered_query1952 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 29 23 9 110 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0364 ordered_query1550 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 23 29 5 110 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0626 ordered_query1948 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 29 23 5 46 3 5 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0632 ordered_query1546 mixed_map046
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_0329_1459 :
    rowColumnCheck integerGrams directData pair0329 1459 = true :=
  row_decoded_column integerGrams directData pair0329 pair1459 1459 pair_query1459.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair1459 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0329 pair1459 5 9 27 28 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0329.permutations
    pair_query1459.permutations (row_hnum_of_cached_queries integerGrams directData pair0329 pair1459 329 1459 64 1 11 15 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0329 pair_query1459 holo_map064 holo_dim1 holo_nums1 entry_holo1_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 27 28 9 42 2 2 12 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0362 ordered_query1885 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 28 27 9 106 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0363 ordered_query1818 mixed_map106
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 27 28 5 106 3 5 12 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0630 ordered_query1881 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 28 27 5 42 2 3 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0631 ordered_query1814 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0095 (by decide +kernel) )) scalar065_12)

theorem coefficient_0329_1581 :
    rowColumnCheck integerGrams directData pair0329 1581 = true :=
  row_decoded_column integerGrams directData pair0329 pair1581 1581 pair_query1581.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair1581 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0329 pair1581 5 9 30 36 0 0 0 0 0 pair_query0329.permutations pair_query1581.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0329 pair1581 329 1581 64 1 11 6 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0329 pair_query1581 holo_map064 holo_dim1 holo_nums1 entry_holo1_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    30 36 9 44 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0365 ordered_query2421 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 36 30 9 108 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0371 ordered_query2019 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 30 36 5 108 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0633 ordered_query2417 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 36 30 5 44 3 5 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0639 ordered_query2015 mixed_map044
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_0329_1718 :
    rowColumnCheck integerGrams directData pair0329 1718 = true :=
  row_decoded_column integerGrams directData pair0329 pair1718 1718 pair_query1718.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair1718 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0329 pair1718 5 9 34 35 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0329.permutations
    pair_query1718.permutations (row_hnum_of_cached_queries integerGrams directData pair0329 pair1718 329 1718 64 1 11 16 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0329 pair_query1718 holo_map064 holo_dim1 holo_nums1 entry_holo1_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 34 35 9 40 2 2 12 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0369 ordered_query2354 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 35 34 9 104 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0370 ordered_query2287 mixed_map104
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 34 35 5 104 3 5 12 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0637 ordered_query2350 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 35 34 5 40 2 3 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0638 ordered_query2283
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0095 (by decide +kernel) )) scalar065_12)

theorem coefficient_0329_1819 :
    rowColumnCheck integerGrams directData pair0329 1819 = true :=
  row_decoded_column integerGrams directData pair0329 pair1819 1819 pair_query1819.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair1819 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0329 pair1819 5 9 37 43 0 0 0 0 0 pair_query0329.permutations pair_query1819.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0329 pair1819 329 1819 64 1 11 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0329 pair_query1819 holo_map064 holo_dim1 holo_nums1 entry_holo1_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    37 43 9 13 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0372 ordered_query2890 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 43 37 9 77 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0378 ordered_query2488 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 37 43 5 77 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0640 ordered_query2886 mixed_map077 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 43 37 5 13 3 5 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0646 ordered_query2484 mixed_map013
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_0329_1928 :
    rowColumnCheck integerGrams directData pair0329 1928 = true :=
  row_decoded_column integerGrams directData pair0329 pair1928 1928 pair_query1928.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair1928 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0329 pair1928 5 9 41 42 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0329.permutations
    pair_query1928.permutations (row_hnum_of_cached_queries integerGrams directData pair0329 pair1928 329 1928 64 1 11 17 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0329 pair_query1928 holo_map064 holo_dim1 holo_nums1 entry_holo1_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 41 42 9 9 2 2 12 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0376 ordered_query2823 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 42 41 9 73 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0377 ordered_query2756 mixed_map073
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 41 42 5 73 3 5 12 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0644 ordered_query2819 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 42 41 5 9 2 3 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0645 ordered_query2752 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0095 (by decide +kernel) )) scalar065_12)

theorem coefficient_0329_2074 :
    rowColumnCheck integerGrams directData pair0329 2074 = true :=
  row_decoded_column integerGrams directData pair0329 pair2074 2074 pair_query2074.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair2074 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0329 pair2074 5 9 47 53 0 0 0 0 0 pair_query0329.permutations pair_query2074.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0329 pair2074 329 2074 64 1 11 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0329 pair_query2074 holo_map064 holo_dim1 holo_nums1 entry_holo1_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    47 53 9 29 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0382 ordered_query3560 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 53 47 9 93 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0388 ordered_query3158 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 47 53 5 93 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0650 ordered_query3556 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 53 47 5 29 3 5 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0656 ordered_query3154 mixed_map029
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_0329_2143 :
    rowColumnCheck integerGrams directData pair0329 2143 = true :=
  row_decoded_column integerGrams directData pair0329 pair2143 2143 pair_query2143.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair2143 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0329 pair2143 5 9 51 52 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0329.permutations
    pair_query2143.permutations (row_hnum_of_cached_queries integerGrams directData pair0329 pair2143 329 2143 64 1 11 18 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0329 pair_query2143 holo_map064 holo_dim1 holo_nums1 entry_holo1_0238 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 51 52 9 25 2 2 12 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0386 ordered_query3493 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 52 51 9 89 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0387 ordered_query3426 mixed_map089
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 51 52 5 89 3 5 12 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0654 ordered_query3489 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 52 51 5 25 2 3 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0655 ordered_query3422 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0095 (by decide +kernel) )) scalar065_12)

theorem coefficient_0329_2229 :
    rowColumnCheck integerGrams directData pair0329 2229 = true :=
  row_decoded_column integerGrams directData pair0329 pair2229 2229 pair_query2229.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair2229 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0329 pair2229 5 9 57 63 0 0 0 0 0 pair_query0329.permutations pair_query2229.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0329 pair2229 329 2229 64 1 11 9 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0329 pair_query2229 holo_map064 holo_dim1 holo_nums1 entry_holo1_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    57 63 9 28 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0392 ordered_query4230 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 63 57 9 92 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0398 ordered_query3828 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 57 63 5 92 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0660 ordered_query4226 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 63 57 5 28 3 5 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0666 ordered_query3824 mixed_map028
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_0329_2258 :
    rowColumnCheck integerGrams directData pair0329 2258 = true :=
  row_decoded_column integerGrams directData pair0329 pair2258 2258 pair_query2258.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair2258 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0329 pair2258 5 9 61 62 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0329.permutations
    pair_query2258.permutations (row_hnum_of_cached_queries integerGrams directData pair0329 pair2258 329 2258 64 1 11 19 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0329 pair_query2258 holo_map064 holo_dim1 holo_nums1 entry_holo1_0239 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 61 62 9 24 2 2 12 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0396 ordered_query4163 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 62 61 9 88 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0397 ordered_query4096 mixed_map088
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 61 62 5 88 3 5 12 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0664 ordered_query4159 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 62 61 5 24 2 3 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0665 ordered_query4092
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0095 (by decide +kernel) )) scalar065_12)

theorem coefficient_0330_0015 :
    rowColumnCheck integerGrams directData pair0330 15 = true :=
  row_decoded_column integerGrams directData pair0330 pair0015 15 pair_query0015.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0330 pair0015 23865452385123749400000000000 0 (-4) (43959003320686355992444273920 +
    (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0330
    pair0015 5 10 0 15 43959003320686355992444273920 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 pair_query0330.permutations pair_query0015.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0330 pair0015 330 15 192 2 12 0 14 1 1 43959003320686355992444273920 43959003320686355992444273920 _ _ IntegerQuarticData.holo2 pair_query0330 pair_query0015 holo_map192 holo_dim2
    holo_nums2 entry_holo2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 0 15 10 12 2 17 27 28 1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query0335
    ordered_query1015 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0503 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 15 0 10 204 2 22 0 28 1 1
    12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query0350 ordered_query0010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0616
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 0 15 5 204 2 17 27 28 1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query0670 ordered_query1010
    mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0503 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 15 0 5 12 2 22 0 28 1 1 12875701554952160401888931520
    12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query0685 ordered_query0005 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0616 (by decide +kernel) )) scalar056_04)

theorem coefficient_0330_0080 :
    rowColumnCheck integerGrams directData pair0330 80 = true :=
  row_decoded_column integerGrams directData pair0330 pair0080 80 pair_query0080.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0330 pair0080 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0330 pair0080 5 10 1 14 0 0 0 0 0 pair_query0330.permutations pair_query0080.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0330 pair0080 330 80 192 2 12 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0330 pair_query0080 holo_map192 holo_dim2 holo_nums2 entry_holo2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1
    14 10 4 1 11 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0336 ordered_query0948 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0472 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 14 1 10 196 2 23 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0349 ordered_query0077 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0653
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 1 14 5 196 2 18 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0671 ordered_query0943 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0530 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 14 1 5 4 1 22 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0684 ordered_query0072 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0881 (by decide +kernel) )) scalar065_10)

theorem coefficient_0330_0144 :
    rowColumnCheck integerGrams directData pair0330 144 = true :=
  row_decoded_column integerGrams directData pair0330 pair0144 144 pair_query0144.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0330 pair0144 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0330 pair0144 5 10 2 13 0 0 0 0 0 pair_query0330.permutations pair_query0144.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0330 pair0144 330 144 192 2 12 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0330 pair_query0144 holo_map192 holo_dim2 holo_nums2 entry_holo2_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    2 13 10 132 2 19 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0337 ordered_query0881 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0559 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 13 2 10 68 1 21 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0348 ordered_query0144 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0842 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2 13 5 68 1 12 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0672 ordered_query0876 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0511 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 13 2 5 132 2 22 8 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0683 ordered_query0139
    mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0624 (by decide +kernel) )) scalar065_10)

theorem coefficient_0330_0207 :
    rowColumnCheck integerGrams directData pair0330 207 = true :=
  row_decoded_column integerGrams directData pair0330 pair0207 207 pair_query0207.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0330 pair0207 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0330 pair0207 5 10 3 12 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0330.permutations
    pair_query0207.permutations (row_hnum_of_cached_queries integerGrams directData pair0330 pair0207 330 207 192 2 12 1 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0330
    pair_query0207 holo_map192 holo_dim2 holo_nums2 entry_holo2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 3 12 10 140 2 18 24 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0338 ordered_query0814 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    12 3 10 76 2 21 9 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0347 ordered_query0211 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0597 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 3 12 5 76 2 18 24 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0673
    ordered_query0809 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 12 3 5 140 2 21 9 28 1 (-1)
    36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0682 ordered_query0206 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0597
    (by decide +kernel) )) scalar056_12)

theorem coefficient_0330_0269 :
    rowColumnCheck integerGrams directData pair0330 269 = true :=
  row_decoded_column integerGrams directData pair0330 pair0269 269 pair_query0269.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0330 pair0269 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0330 pair0269 5 10 4 11 0 0 0 0 0 pair_query0330.permutations pair_query0269.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0330 pair0269 330 269 192 2 12 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0330 pair_query0269 holo_map192 holo_dim2 holo_nums2 entry_holo2_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    4 11 10 8 1 11 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0339 ordered_query0747 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0472 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 11 4 10 200 2 26 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0346 ordered_query0278 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0752 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 4 11 5 200 2 21 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0674 ordered_query0742 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0611 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 11 4 5 8 1 22 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0681 ordered_query0273 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0881 (by decide +kernel) )) scalar065_10)

theorem coefficient_0330_0330 :
    rowColumnCheck integerGrams directData pair0330 330 = true :=
  row_decoded_column integerGrams directData pair0330 pair0330 330 pair_query0330.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0330 pair0330 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0330
    pair0330 5 10 5 10 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query0330.permutations pair_query0330.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0330 pair0330 330 330 192 2 12 12 14 1 1 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query0330 pair_query0330 holo_map192
    holo_dim2 holo_nums2 entry_holo2_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 10 10 0 0 5 10 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query0340 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0345 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 10 5
    10 192 2 27 27 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query0345 ordered_query0345 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0783 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 5 10 5 192 2 22 22 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query0675
    ordered_query0675 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0638 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 5 5 0 0 10 5 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query0680 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_0675 (by decide +kernel) )) scalar056_15)

theorem coefficient_0330_0390 :
    rowColumnCheck integerGrams directData pair0330 390 = true :=
  row_decoded_column integerGrams directData pair0330 pair0390 390 pair_query0390.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0330 pair0390 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0330 pair0390 5 10 6 9 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query0330.permutations
    pair_query0390.permutations (row_hnum_of_cached_queries integerGrams directData pair0330 pair0390 330 390 192 2 12 13 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query0330
    pair_query0390 holo_map192 holo_dim2 holo_nums2 entry_holo2_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 6 9 10 128 1 31 32 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070)
    IntegerQuarticData.mixed1 ordered_query0341 ordered_query0613 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    9 6 10 64 1 31 32 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0344 ordered_query0412 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6 9 5 64 1 22 21 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0676
    ordered_query0608 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0901 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9 6 5 128 1 22 21 40 (-1) (-1)
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0679 ordered_query0407 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0901
    (by decide +kernel) )) scalar056_11)

theorem coefficient_0330_0449 :
    rowColumnCheck integerGrams directData pair0330 449 = true :=
  row_decoded_column integerGrams directData pair0330 pair0449 449 pair_query0449.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0330 pair0449 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0330 pair0449 5 10 7 8 0 0 0 0 0 pair_query0330.permutations pair_query0449.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0330 pair0449 330 449 192 2 12 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0330 pair_query0449 holo_map192 holo_dim2 holo_nums2 entry_holo2_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    7 8 10 136 1 21 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0342 ordered_query0546 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0842 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 8 7 10 72 2 25 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0343 ordered_query0479 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0727 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 7 8 5 72 2 22 20 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0677 ordered_query0541 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0636 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8 7 5 136 1 12 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0678 ordered_query0474 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0511 (by decide +kernel) )) scalar065_10)

theorem coefficient_0330_1105 :
    rowColumnCheck integerGrams directData pair0330 1105 = true :=
  row_decoded_column integerGrams directData pair0330 pair1105 1105 pair_query1105.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0330 pair1105 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0330 pair1105 5 10 19 22 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0330.permutations
    pair_query1105.permutations (row_hnum_of_cached_queries integerGrams directData pair0330 pair1105 330 1105 192 2 12 2 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0330
    pair_query1105 holo_map192 holo_dim2 holo_nums2 entry_holo2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 19 22 10 142 3 3 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0354 ordered_query1484 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    22 19 10 78 3 5 10 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0357 ordered_query1283 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 19 22 5 78 3 3 13 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0689
    ordered_query1479 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 22 19 5 142 3 5 10 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0692 ordered_query1278 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) )) scalar063_02)

theorem coefficient_0330_1420 :
    rowColumnCheck integerGrams directData pair0330 1420 = true :=
  row_decoded_column integerGrams directData pair0330 pair1420 1420 pair_query1420.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0330 pair1420 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0330 pair1420 5 10 26 29 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0330.permutations
    pair_query1420.permutations (row_hnum_of_cached_queries integerGrams directData pair0330 pair1420 330 1420 192 2 12 3 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0330
    pair_query1420 holo_map192 holo_dim2 holo_nums2 entry_holo2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 26 29 10 174 3 3 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0361 ordered_query1953 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    29 26 10 110 3 5 10 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0364 ordered_query1752 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 26 29 5 110 3 3 13 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0696
    ordered_query1948 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 29 26 5 174 3 5 10 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0699 ordered_query1747 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) )) scalar063_02)

theorem coefficient_0330_1686 :
    rowColumnCheck integerGrams directData pair0330 1686 = true :=
  row_decoded_column integerGrams directData pair0330 pair1686 1686 pair_query1686.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0330 pair1686 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0330 pair1686 5 10 33 36 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0330.permutations
    pair_query1686.permutations (row_hnum_of_cached_queries integerGrams directData pair0330 pair1686 330 1686 192 2 12 4 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0330
    pair_query1686 holo_map192 holo_dim2 holo_nums2 entry_holo2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 33 36 10 172 3 3 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0368 ordered_query2422 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    36 33 10 108 3 5 10 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0371 ordered_query2221 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 33 36 5 108 3 3 13 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0703
    ordered_query2417 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 36 33 5 172 3 5 10 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0706 ordered_query2216 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) )) scalar063_02)

theorem coefficient_0330_1903 :
    rowColumnCheck integerGrams directData pair0330 1903 = true :=
  row_decoded_column integerGrams directData pair0330 pair1903 1903 pair_query1903.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0330 pair1903 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0330 pair1903 5 10 40 43 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0330.permutations
    pair_query1903.permutations (row_hnum_of_cached_queries integerGrams directData pair0330 pair1903 330 1903 192 2 12 5 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0330
    pair_query1903 holo_map192 holo_dim2 holo_nums2 entry_holo2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 40 43 10 141 3 3 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0375 ordered_query2891 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    43 40 10 77 3 5 10 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0378 ordered_query2690 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 40 43 5 77 3 3 13 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0710
    ordered_query2886 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 43 40 5 141 3 5 10 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0713 ordered_query2685 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) )) scalar063_02)

theorem coefficient_0330_2128 :
    rowColumnCheck integerGrams directData pair0330 2128 = true :=
  row_decoded_column integerGrams directData pair0330 pair2128 2128 pair_query2128.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0330 pair2128 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0330 pair2128 5 10 50 53 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0330.permutations
    pair_query2128.permutations (row_hnum_of_cached_queries integerGrams directData pair0330 pair2128 330 2128 192 2 12 6 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0330
    pair_query2128 holo_map192 holo_dim2 holo_nums2 entry_holo2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 50 53 10 157 3 3 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0385 ordered_query3561 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    53 50 10 93 3 5 10 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0388 ordered_query3360 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 50 53 5 93 3 3 13 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0720
    ordered_query3556 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 53 50 5 157 3 5 10 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0723 ordered_query3355 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) )) scalar063_02)

theorem coefficient_0330_2253 :
    rowColumnCheck integerGrams directData pair0330 2253 = true :=
  row_decoded_column integerGrams directData pair0330 pair2253 2253 pair_query2253.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0330 pair2253 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0330 pair2253 5 10 60 63 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0330.permutations
    pair_query2253.permutations (row_hnum_of_cached_queries integerGrams directData pair0330 pair2253 330 2253 192 2 12 7 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0330
    pair_query2253 holo_map192 holo_dim2 holo_nums2 entry_holo2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 60 63 10 156 3 3 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0395 ordered_query4231 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    63 60 10 92 3 5 10 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0398 ordered_query4030 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 60 63 5 92 3 3 13 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0730
    ordered_query4226 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 63 60 5 156 3 5 10 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0733 ordered_query4025 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) )) scalar063_02)

theorem coefficient_0331_0014 :
    rowColumnCheck integerGrams directData pair0331 14 = true :=
  row_decoded_column integerGrams directData pair0331 pair0014 14 pair_query0014.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0331 pair0014 23865452385123749400000000000 0 4 ((-43959003320686355992444273920) +
    ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0331 pair0014 5 11 0 14 (-43959003320686355992444273920) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) pair_query0331.permutations
    pair_query0014.permutations (row_hnum_of_cached_queries integerGrams directData pair0331 pair0014 331 14 200 2 13 0 14 1 1 (-43959003320686355992444273920) (-43959003320686355992444273920) _ _ IntegerQuarticData.holo2 pair_query0331
    pair_query0014 holo_map200 holo_dim2 holo_nums2 entry_holo2_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 0 14 11 12 2 17 26 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query0335 ordered_query0949 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0502 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    14 0 11 196 2 23 0 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query0349 ordered_query0011 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0644 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 0 14 5 196 2 17 26 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query0737
    ordered_query0943 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0502 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 14 0 5 12 2 23 0 28 1 1
    (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query0751 ordered_query0005 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0644
    (by decide +kernel) )) scalar056_10)

theorem coefficient_0331_0081 :
    rowColumnCheck integerGrams directData pair0331 81 = true :=
  row_decoded_column integerGrams directData pair0331 pair0081 81 pair_query0081.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0331 pair0081 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0331 pair0081 5 11 1 15 0 0 0 0 0 pair_query0331.permutations pair_query0081.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0331 pair0081 331 81 200 2 13 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0331 pair_query0081 holo_map200 holo_dim2 holo_nums2 entry_holo2_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1
    15 11 4 1 11 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0336 ordered_query1016 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0473 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 15 1 11 204 2 22 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0350 ordered_query0078 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0624
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 1 15 5 204 2 19 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0738 ordered_query1010 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0559 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 15 1 5 4 1 23 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0752 ordered_query0072 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0921 (by decide +kernel) )) scalar065_10)

theorem coefficient_0331_0143 :
    rowColumnCheck integerGrams directData pair0331 143 = true :=
  row_decoded_column integerGrams directData pair0331 pair0143 143 pair_query0143.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0331 pair0143 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0331
    pair0143 5 11 2 12 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0331.permutations pair_query0143.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0331 pair0143 331 143 200 2 13 1 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0331 pair_query0143 holo_map200
    holo_dim2 holo_nums2 entry_holo2_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 2 12 11 132 2 19 24 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0337 ordered_query0815 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0556 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 12 2 11 76 2 21 8 28 (-1)
    1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0347 ordered_query0145 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0596
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 2 12 5 76 2 19 24 28 1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0739 ordered_query0809
    mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0556 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 12 2 5 132 2 21 8 28 1 (-1) (-36054716399599463140659507423)
    36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0749 ordered_query0139 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0596 (by decide +kernel) )) scalar056_00)

theorem coefficient_0331_0208 :
    rowColumnCheck integerGrams directData pair0331 208 = true :=
  row_decoded_column integerGrams directData pair0331 pair0208 208 pair_query0208.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0331 pair0208 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0331 pair0208 5 11 3 13 0 0 0 0 0 pair_query0331.permutations pair_query0208.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0331 pair0208 331 208 200 2 13 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0331 pair_query0208 holo_map200 holo_dim2 holo_nums2 entry_holo2_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    3 13 11 140 2 18 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0338 ordered_query0882 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0530 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 13 3 11 68 1 21 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0348 ordered_query0212 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0843 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 3 13 5 68 1 13 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0740 ordered_query0876 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 13 3 5 140 2 23 9 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0750 ordered_query0206
    mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0653 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
