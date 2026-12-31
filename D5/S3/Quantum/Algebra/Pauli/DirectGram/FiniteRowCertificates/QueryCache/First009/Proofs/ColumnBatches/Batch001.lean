/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First009/Proofs/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First009/Proofs/ColumnBatches/Batch001.coefficient_0569_0264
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Entries011Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0569_0264 :
    rowColumnCheck integerGrams directData pair0569 264 = true :=
  row_decoded_column integerGrams directData pair0569 pair0264 264 pair_query0264.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0569 pair0264 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0569 pair0264 9 11 4 6 0 0 0 0 0 pair_query0569.permutations pair_query0264.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0569 pair0264 569 264 136 1 12 1 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0569 pair_query0264 holo_map136 holo_dim1 holo_nums1 entry_holo1_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    4 6 11 72 2 21 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0607 ordered_query0413 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0614 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 6 4 11 192 2 23 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0609 ordered_query0279 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0668 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 4 6 9 192 2 21 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0741 ordered_query0411 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0614 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 6 4 9 72 2 23 24 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0743 ordered_query0277
    mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0668 (by decide +kernel) )) scalar065_10)

theorem coefficient_0569_0327 :
    rowColumnCheck integerGrams directData pair0569 327 = true :=
  row_decoded_column integerGrams directData pair0569 pair0327 327 pair_query0327.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0569 pair0327 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0569 pair0327 9 11 5 7 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query0569.permutations
    pair_query0327.permutations (row_hnum_of_cached_queries integerGrams directData pair0569 pair0327 569 327 136 1 12 11 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query0569
    pair_query0327 holo_map136 holo_dim1 holo_nums1 entry_holo1_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 5 7 11 64 1 21 33 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query0608 ordered_query0480 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0873 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    7 5 11 200 2 22 26 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0610 ordered_query0346 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0642 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 5 7 9 200 2 23 27 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0742
    ordered_query0478 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0671 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 7 5 9 64 1 23 31 40 (-1) (-1)
    22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query0744 ordered_query0344 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0951
    (by decide +kernel) )) scalar065_13)

theorem coefficient_0569_0510 :
    rowColumnCheck integerGrams directData pair0569 510 = true :=
  row_decoded_column integerGrams directData pair0569 pair0510 510 pair_query0510.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0569 pair0510 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0569 pair0510 9 11 8 10 0 0 0 0 0 pair_query0569.permutations pair_query0510.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0569 pair0510 569 510 136 1 12 2 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0569 pair_query0510 holo_map136 holo_dim1 holo_nums1 entry_holo1_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    8 10 11 8 1 12 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0611 ordered_query0681 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0502 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 10 8 11 128 1 32 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0613 ordered_query0547 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 8 10 9 128 1 12 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0745 ordered_query0679 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0502 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 10 8 9 8 1 32 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0747 ordered_query0545 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1282 (by decide +kernel) )) scalar065_10)

theorem coefficient_0569_0569 :
    rowColumnCheck integerGrams directData pair0569 569 = true :=
  row_decoded_column integerGrams directData pair0569 pair0569 569 pair_query0569.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0569 pair0569 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0569
    pair0569 9 11 9 11 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query0569.permutations pair_query0569.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0569 pair0569 569 569 136 1 12 12 20 (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query0569 pair_query0569 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 11 11 0 0 9 11 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query0612 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0614 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 11 9
    11 136 1 22 22 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query0614 ordered_query0614 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0902 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 9 11 9 136 1 32 32 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query0746
    ordered_query0746 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1312 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 9 9 0 0 11 9 67 1 1
    21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query0748 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_0746 (by decide +kernel) )) scalar065_14)

theorem coefficient_0569_0740 :
    rowColumnCheck integerGrams directData pair0569 740 = true :=
  row_decoded_column integerGrams directData pair0569 pair0740 740 pair_query0740.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0569 pair0740 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0569 pair0740 9 11 12 14 0 0 0 0 0 pair_query0569.permutations pair_query0740.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0569 pair0740 569 740 136 1 12 3 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0569 pair_query0740 holo_map136 holo_dim1 holo_nums1 entry_holo1_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    12 14 11 12 2 21 26 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0615 ordered_query0949 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0614 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 14 12 11 132 2 23 24 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0617 ordered_query0815 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0668 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 12 14 9 132 2 21 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0749 ordered_query0947 mixed_map132 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0614 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 14 12 9 12 2 23 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0751 ordered_query0813 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0668 (by decide +kernel) )) scalar065_10)

theorem coefficient_0569_0795 :
    rowColumnCheck integerGrams directData pair0569 795 = true :=
  row_decoded_column integerGrams directData pair0569 pair0795 795 pair_query0795.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0569 pair0795 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0569 pair0795 9 11 13 15 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query0569.permutations
    pair_query0795.permutations (row_hnum_of_cached_queries integerGrams directData pair0569 pair0795 569 795 136 1 12 13 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query0569
    pair_query0795 holo_map136 holo_dim1 holo_nums1 entry_holo1_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 13 15 11 4 1 21 33 40 1 1 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query0616 ordered_query1016 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0873 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    15 13 11 140 2 22 26 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0618 ordered_query0882 mixed_map140 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0642 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 13 15 9 140 2 23 27 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query0750 ordered_query1014 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0671 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    15 13 9 4 1 23 31 40 1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query0752 ordered_query0880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0951 (by decide +kernel) )) scalar065_13)

theorem coefficient_0569_0954 :
    rowColumnCheck integerGrams directData pair0569 954 = true :=
  row_decoded_column integerGrams directData pair0569 pair0954 954 pair_query0954.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0569 pair0954 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0569 pair0954 9 11 16 18 0 0 0 0 0 pair_query0569.permutations pair_query0954.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0569 pair0954 569 954 136 1 12 4 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0569 pair_query0954 holo_map136 holo_dim1 holo_nums1 entry_holo1_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    16 18 11 78 3 2 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0619 ordered_query1217 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 18 16 11 198 3 4 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0621 ordered_query1083 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 16 18 9 198 3 2 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0753 ordered_query1215 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 18 16 9 78 3 4 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0755 ordered_query1081 mixed_map078
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) )) scalar065_10)

theorem coefficient_0569_1005 :
    rowColumnCheck integerGrams directData pair0569 1005 = true :=
  row_decoded_column integerGrams directData pair0569 pair1005 1005 pair_query1005.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0569 pair1005 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0569 pair1005 9 11 17 19 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0569.permutations
    pair_query1005.permutations (row_hnum_of_cached_queries integerGrams directData pair0569 pair1005 569 1005 136 1 12 14 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0569 pair_query1005 holo_map136 holo_dim1 holo_nums1 entry_holo1_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 17 19 11 70 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0620 ordered_query1284 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 19 17 11 206 3 3 9 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0622 ordered_query1150 mixed_map206
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 17 19 9 206 3 4 10 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0754 ordered_query1282 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0082 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 19 17 9 70 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0756 ordered_query1148 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_0569_1290 :
    rowColumnCheck integerGrams directData pair0569 1290 = true :=
  row_decoded_column integerGrams directData pair0569 pair1290 1290 pair_query1290.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0569 pair1290 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0569 pair1290 9 11 23 25 0 0 0 0 0 pair_query0569.permutations pair_query1290.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0569 pair1290 569 1290 136 1 12 5 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0569 pair_query1290 holo_map136 holo_dim1 holo_nums1 entry_holo1_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    23 25 11 110 3 2 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0626 ordered_query1686 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 25 23 11 230 3 4 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0628 ordered_query1552 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 23 25 9 230 3 2 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0760 ordered_query1684 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 25 23 9 110 3 4 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0762 ordered_query1550 mixed_map110
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) )) scalar065_10)

theorem coefficient_0569_1334 :
    rowColumnCheck integerGrams directData pair0569 1334 = true :=
  row_decoded_column integerGrams directData pair0569 pair1334 1334 pair_query1334.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0569 pair1334 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0569 pair1334 9 11 24 26 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0569.permutations
    pair_query1334.permutations (row_hnum_of_cached_queries integerGrams directData pair0569 pair1334 569 1334 136 1 12 15 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0569 pair_query1334 holo_map136 holo_dim1 holo_nums1 entry_holo1_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 24 26 11 102 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0627 ordered_query1753 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 26 24 11 238 3 3 9 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0629 ordered_query1619 mixed_map238
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 24 26 9 238 3 4 10 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0761 ordered_query1751 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0082 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 26 24 9 102 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0763 ordered_query1617 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_0569_1577 :
    rowColumnCheck integerGrams directData pair0569 1577 = true :=
  row_decoded_column integerGrams directData pair0569 pair1577 1577 pair_query1577.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0569 pair1577 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0569 pair1577 9 11 30 32 0 0 0 0 0 pair_query0569.permutations pair_query1577.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0569 pair1577 569 1577 136 1 12 6 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0569 pair_query1577 holo_map136 holo_dim1 holo_nums1 entry_holo1_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    30 32 11 108 3 2 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0633 ordered_query2155 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 32 30 11 228 3 4 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0635 ordered_query2021 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 30 32 9 228 3 2 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0767 ordered_query2153 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 32 30 9 108 3 4 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0769 ordered_query2019 mixed_map108
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) )) scalar065_10)

theorem coefficient_0569_1614 :
    rowColumnCheck integerGrams directData pair0569 1614 = true :=
  row_decoded_column integerGrams directData pair0569 pair1614 1614 pair_query1614.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0569 pair1614 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0569 pair1614 9 11 31 33 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0569.permutations
    pair_query1614.permutations (row_hnum_of_cached_queries integerGrams directData pair0569 pair1614 569 1614 136 1 12 16 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0569 pair_query1614 holo_map136 holo_dim1 holo_nums1 entry_holo1_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 31 33 11 100 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0634 ordered_query2222 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 33 31 11 236 3 3 9 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0636 ordered_query2088 mixed_map236
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 31 33 9 236 3 4 10 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0768 ordered_query2220 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0082 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 33 31 9 100 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0770 ordered_query2086
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_0569_1815 :
    rowColumnCheck integerGrams directData pair0569 1815 = true :=
  row_decoded_column integerGrams directData pair0569 pair1815 1815 pair_query1815.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0569 pair1815 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0569 pair1815 9 11 37 39 0 0 0 0 0 pair_query0569.permutations pair_query1815.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0569 pair1815 569 1815 136 1 12 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0569 pair_query1815 holo_map136 holo_dim1 holo_nums1 entry_holo1_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    37 39 11 77 3 2 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0640 ordered_query2624 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 39 37 11 197 3 4 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0642 ordered_query2490 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 37 39 9 197 3 2 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0774 ordered_query2622 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 39 37 9 77 3 4 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0776 ordered_query2488 mixed_map077
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) )) scalar065_10)

theorem coefficient_0569_1845 :
    rowColumnCheck integerGrams directData pair0569 1845 = true :=
  row_decoded_column integerGrams directData pair0569 pair1845 1845 pair_query1845.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0569 pair1845 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0569 pair1845 9 11 38 40 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0569.permutations
    pair_query1845.permutations (row_hnum_of_cached_queries integerGrams directData pair0569 pair1845 569 1845 136 1 12 17 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0569 pair_query1845 holo_map136 holo_dim1 holo_nums1 entry_holo1_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 38 40 11 69 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0641 ordered_query2691 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 40 38 11 205 3 3 9 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0643 ordered_query2557 mixed_map205
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 38 40 9 205 3 4 10 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0775 ordered_query2689 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0082 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 40 38 9 69 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0777 ordered_query2555 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_0569_2070 :
    rowColumnCheck integerGrams directData pair0569 2070 = true :=
  row_decoded_column integerGrams directData pair0569 pair2070 2070 pair_query2070.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0569 pair2070 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0569 pair2070 9 11 47 49 0 0 0 0 0 pair_query0569.permutations pair_query2070.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0569 pair2070 569 2070 136 1 12 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0569 pair_query2070 holo_map136 holo_dim1 holo_nums1 entry_holo1_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    47 49 11 93 3 2 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0650 ordered_query3294 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 49 47 11 213 3 4 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0652 ordered_query3160 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 47 49 9 213 3 2 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0784 ordered_query3292 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 49 47 9 93 3 4 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0786 ordered_query3158 mixed_map093
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) )) scalar065_10)

theorem coefficient_0569_2090 :
    rowColumnCheck integerGrams directData pair0569 2090 = true :=
  row_decoded_column integerGrams directData pair0569 pair2090 2090 pair_query2090.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0569 pair2090 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0569 pair2090 9 11 48 50 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0569.permutations
    pair_query2090.permutations (row_hnum_of_cached_queries integerGrams directData pair0569 pair2090 569 2090 136 1 12 18 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0569 pair_query2090 holo_map136 holo_dim1 holo_nums1 entry_holo1_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 48 50 11 85 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0651 ordered_query3361 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 50 48 11 221 3 3 9 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0653 ordered_query3227 mixed_map221
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 48 50 9 221 3 4 10 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0785 ordered_query3359 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0082 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 50 48 9 85 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0787 ordered_query3225 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_0569_2225 :
    rowColumnCheck integerGrams directData pair0569 2225 = true :=
  row_decoded_column integerGrams directData pair0569 pair2225 2225 pair_query2225.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0569 pair2225 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0569 pair2225 9 11 57 59 0 0 0 0 0 pair_query0569.permutations pair_query2225.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0569 pair2225 569 2225 136 1 12 9 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0569 pair_query2225 holo_map136 holo_dim1 holo_nums1 entry_holo1_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    57 59 11 92 3 2 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0660 ordered_query3964 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 59 57 11 212 3 4 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0662 ordered_query3830 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 57 59 9 212 3 2 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0794 ordered_query3962 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 59 57 9 92 3 4 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0796 ordered_query3828 mixed_map092
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) )) scalar065_10)

theorem coefficient_0569_2235 :
    rowColumnCheck integerGrams directData pair0569 2235 = true :=
  row_decoded_column integerGrams directData pair0569 pair2235 2235 pair_query2235.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0569 pair2235 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0569 pair2235 9 11 58 60 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0569.permutations
    pair_query2235.permutations (row_hnum_of_cached_queries integerGrams directData pair0569 pair2235 569 2235 136 1 12 19 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0569 pair_query2235 holo_map136 holo_dim1 holo_nums1 entry_holo1_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 58 60 11 84 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0661 ordered_query4031 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 60 58 11 220 3 3 9 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0663 ordered_query3897 mixed_map220
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 58 60 9 220 3 4 10 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0795 ordered_query4029 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0082 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 60 58 9 84 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0797 ordered_query3895
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_0570_0005 :
    rowColumnCheck integerGrams directData pair0570 5 = true :=
  row_decoded_column integerGrams directData pair0570 pair0005 5 pair_query0005.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0570 pair0005 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0570 pair0005 9 12 0 5 0 0 0 0 0 pair_query0570.permutations pair_query0005.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0570 pair0005 570 5 12 2 11 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0570 pair_query0005 holo_map012 holo_dim2 holo_nums2 entry_holo2_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 0 5 12
    76 2 17 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0603 ordered_query0347 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0497 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 5 0 12 64 1 21 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0608 ordered_query0012 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0840 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 12 0 5 9 64 1 10 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0804 ordered_query0344 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0431 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 5 0 9 76 2 24 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0809 ordered_query0009 mixed_map076 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0672 (by decide +kernel) )) scalar065_10)

theorem coefficient_0570_0070 :
    rowColumnCheck integerGrams directData pair0570 70 = true :=
  row_decoded_column integerGrams directData pair0570 pair0070 70 pair_query0070.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0570 pair0070 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0570 pair0070 9 12 1 4 0 0 0 0 0 pair_query0570.permutations pair_query0070.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0570 pair0070 570 70 12 2 11 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0570 pair_query0070 holo_map012 holo_dim2 holo_nums2 entry_holo2_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 1 4
    12 68 1 11 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0604 ordered_query0280 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0460 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 4 1 12 72 2 21 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0607 ordered_query0079 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0589 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 1 4 9 72 2 10 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0805 ordered_query0277 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 4 1 9 68 1 30 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0808 ordered_query0076 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1201 (by decide +kernel) )) scalar065_10)

theorem coefficient_0570_0138 :
    rowColumnCheck integerGrams directData pair0570 138 = true :=
  row_decoded_column integerGrams directData pair0570 pair0138 138 pair_query0138.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0570 pair0138 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0570 pair0138 9 12 2 7 181455657647865285794310501300 (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165) pair_query0570.permutations
    pair_query0138.permutations (row_hnum_of_cached_queries integerGrams directData pair0570 pair0138 570 138 12 2 11 8 14 1 1 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0570
    pair_query0138 holo_map012 holo_dim2 holo_nums2 entry_holo2_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 2 7 12 196 2 19 21 28 (-1) (-1) (-34242231940427512342629963675)
    (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query0605 ordered_query0481 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0553 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 7 2 12 200 2 22 1 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0610 ordered_query0146 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0617 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 2 7 9 200 2 10 27 28 1 1 (-8754044484232528676503037730)
    (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0806 ordered_query0478 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0307 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 7 2 9 196 2 24 8 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0811 ordered_query0143 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0680 (by decide +kernel) )) scalar056_03)

theorem coefficient_0570_0201 :
    rowColumnCheck integerGrams directData pair0570 201 = true :=
  row_decoded_column integerGrams directData pair0570 pair0201 201 pair_query0201.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0570 pair0201 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0570
    pair0201 9 12 3 6 (-181455657647865285794310501300) 34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165 pair_query0570.permutations pair_query0201.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0570 pair0201 570 201 12 2 11 9 14 1 1 (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0570 pair_query0201 holo_map012
    holo_dim2 holo_nums2 entry_holo2_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 3 6 12 204 2 18 21 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
    ordered_query0606 ordered_query0414 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0525 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 6 3 12 192 2 23 1 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0609 ordered_query0213 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0645
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 3 6 9 192 2 10 26 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0807 ordered_query0411 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 6 3 9 204 2 24 9 28 (-1) (-1) 34243527198477718498674462165
    34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0810 ordered_query0210 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0681 (by decide +kernel) )) scalar056_08)

theorem coefficient_0570_0513 :
    rowColumnCheck integerGrams directData pair0570 513 = true :=
  row_decoded_column integerGrams directData pair0570 pair0513 513 pair_query0513.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0570 pair0513 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0570 pair0513 9 12 8 13 (-184442809528552495319483134050) 56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365 pair_query0570.permutations
    pair_query0513.permutations (row_hnum_of_cached_queries integerGrams directData pair0570 pair0513 570 513 12 2 11 10 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query0570
    pair_query0513 holo_map012 holo_dim2 holo_nums2 entry_holo2_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 8 13 12 8 1 12 13 40 1 1 56544334180757666293273558335 56544334180757666293273558335
    IntegerQuarticData.mixed1 ordered_query0611 ordered_query0883 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0493 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    13 8 12 4 1 21 20 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0616 ordered_query0548 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0860 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 8 13 9 4 1 30 31 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0812
    ordered_query0880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 13 8 9 8 1 3 2 40 1 1
    57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0817 ordered_query0545 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0122
    (by decide +kernel) )) scalar056_09)

theorem coefficient_0570_0570 :
    rowColumnCheck integerGrams directData pair0570 570 = true :=
  row_decoded_column integerGrams directData pair0570 pair0570 570 pair_query0570.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0570 pair0570 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0570 pair0570 9 12 9 12 189990869593946265238772052675 (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980) pair_query0570.permutations
    pair_query0570.permutations (row_hnum_of_cached_queries integerGrams directData pair0570 pair0570 570 570 12 2 11 11 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0570
    pair_query0570 holo_map012 holo_dim2 holo_nums2 entry_holo2_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 12 12 0 0 9 12 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0612 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0615 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 12 9 12 12 2 21 21 28 1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query0615 ordered_query0615 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0609 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 9 12 9 12 2 24 24 28 1 1 63739462047788371925818057320 63739462047788371925818057320
    IntegerQuarticData.mixed2 ordered_query0813 ordered_query0813 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0696 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    12 9 9 0 0 12 9 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query0816 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0813 (by decide +kernel) )) scalar056_14)

theorem coefficient_0570_0630 :
    rowColumnCheck integerGrams directData pair0570 630 = true :=
  row_decoded_column integerGrams directData pair0570 pair0630 630 pair_query0630.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0570 pair0630 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0570 pair0630 9 12 10 15 0 0 0 0 0 pair_query0570.permutations pair_query0630.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0570 pair0630 570 630 12 2 11 12 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0570 pair_query0630 holo_map012 holo_dim2 holo_nums2 entry_holo2_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 10
    15 12 128 1 32 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0613 ordered_query1017 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1293 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 15 10 12 140 2 22 21 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0618 ordered_query0682 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0637 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 10 15 9 140 2 24 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0814 ordered_query1014 mixed_map140 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0699 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 15 10 9 128 1 3 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0819 ordered_query0679 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0142 (by decide +kernel) )) scalar065_10)

theorem coefficient_0570_0685 :
    rowColumnCheck integerGrams directData pair0570 685 = true :=
  row_decoded_column integerGrams directData pair0570 pair0685 685 pair_query0685.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0570 pair0685 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0570 pair0685 9 12 11 14 0 0 0 0 0 pair_query0570.permutations pair_query0685.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0570 pair0685 570 685 12 2 11 13 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0570 pair_query0685 holo_map012 holo_dim2 holo_nums2 entry_holo2_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 11
    14 12 136 1 22 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0614 ordered_query0950 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0893 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 14 11 12 132 2 23 21 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0617 ordered_query0749 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0665 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 11 14 9 132 2 24 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0815 ordered_query0947 mixed_map132 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0698 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 14 11 9 136 1 3 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0818 ordered_query0746 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0152 (by decide +kernel) )) scalar065_10)

theorem coefficient_0570_1006 :
    rowColumnCheck integerGrams directData pair0570 1006 = true :=
  row_decoded_column integerGrams directData pair0570 pair1006 1006 pair_query1006.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0570 pair1006 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0570 pair1006 9 12 17 20 0 0 0 0 0 pair_query0570.permutations pair_query1006.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0570 pair1006 570 1006 12 2 11 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0570 pair_query1006 holo_map012 holo_dim2 holo_nums2 entry_holo2_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 17
    20 12 70 2 2 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0620 ordered_query1352 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 20 17 12 74 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0623 ordered_query1151 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 17 20 9 74 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0821 ordered_query1349 mixed_map074 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 20 17 9 70 2 9 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0824 ordered_query1148 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0570_1335 :
    rowColumnCheck integerGrams directData pair0570 1335 = true :=
  row_decoded_column integerGrams directData pair0570 pair1335 1335 pair_query1335.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0570 pair1335 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0570 pair1335 9 12 24 27 0 0 0 0 0 pair_query0570.permutations pair_query1335.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0570 pair1335 570 1335 12 2 11 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0570 pair_query1335 holo_map012 holo_dim2 holo_nums2 entry_holo2_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 24
    27 12 102 2 2 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0627 ordered_query1821 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 27 24 12 106 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0630 ordered_query1620 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 24 27 9 106 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0828 ordered_query1818 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 27 24 9 102 2 9 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0831 ordered_query1617 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0570_1615 :
    rowColumnCheck integerGrams directData pair0570 1615 = true :=
  row_decoded_column integerGrams directData pair0570 pair1615 1615 pair_query1615.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0570 pair1615 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0570 pair1615 9 12 31 34 0 0 0 0 0 pair_query0570.permutations pair_query1615.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0570 pair1615 570 1615 12 2 11 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0570 pair_query1615 holo_map012 holo_dim2 holo_nums2 entry_holo2_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 31
    34 12 100 2 2 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0634 ordered_query2290 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 34 31 12 104 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0637 ordered_query2089 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 31 34 9 104 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0835 ordered_query2287 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 34 31 9 100 2 9 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0838 ordered_query2086
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0570_1846 :
    rowColumnCheck integerGrams directData pair0570 1846 = true :=
  row_decoded_column integerGrams directData pair0570 pair1846 1846 pair_query1846.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0570 pair1846 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0570 pair1846 9 12 38 41 0 0 0 0 0 pair_query0570.permutations pair_query1846.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0570 pair1846 570 1846 12 2 11 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0570 pair_query1846 holo_map012 holo_dim2 holo_nums2 entry_holo2_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 38
    41 12 69 2 2 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0641 ordered_query2759 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 41 38 12 73 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0644 ordered_query2558 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 38 41 9 73 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0842 ordered_query2756 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 41 38 9 69 2 9 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0845 ordered_query2555 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0570_2091 :
    rowColumnCheck integerGrams directData pair0570 2091 = true :=
  row_decoded_column integerGrams directData pair0570 pair2091 2091 pair_query2091.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0570 pair2091 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0570 pair2091 9 12 48 51 0 0 0 0 0 pair_query0570.permutations pair_query2091.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0570 pair2091 570 2091 12 2 11 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0570 pair_query2091 holo_map012 holo_dim2 holo_nums2 entry_holo2_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 48
    51 12 85 2 2 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0651 ordered_query3429 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 51 48 12 89 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0654 ordered_query3228 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 48 51 9 89 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0852 ordered_query3426 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 51 48 9 85 2 9 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0855 ordered_query3225 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0570_2236 :
    rowColumnCheck integerGrams directData pair0570 2236 = true :=
  row_decoded_column integerGrams directData pair0570 pair2236 2236 pair_query2236.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0570 pair2236 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0570 pair2236 9 12 58 61 0 0 0 0 0 pair_query0570.permutations pair_query2236.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0570 pair2236 570 2236 12 2 11 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0570 pair_query2236 holo_map012 holo_dim2 holo_nums2 entry_holo2_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 58
    61 12 84 2 2 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0661 ordered_query4099 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 61 58 12 88 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0664 ordered_query3898 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 58 61 9 88 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0862 ordered_query4096 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 61 58 9 84 2 9 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0865 ordered_query3895
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0571_0004 :
    rowColumnCheck integerGrams directData pair0571 4 = true :=
  row_decoded_column integerGrams directData pair0571 pair0004 4 pair_query0004.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair0004 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0571 pair0004 9 13 0 4 0 0 0 0 0 pair_query0571.permutations pair_query0004.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0571 pair0004 571 4 4 1 11 0 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0571 pair_query0004 holo_map004 holo_dim1 holo_nums1 entry_holo1_0220 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 0 4 13
    76 2 17 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0603 ordered_query0281 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0496 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 4 0 13 72 2 21 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0607 ordered_query0013 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0588 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 13 0 4 9 72 2 17 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0871 ordered_query0277 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0500 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 4 0 9 76 2 25 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0875 ordered_query0009 mixed_map076 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0700 (by decide +kernel) )) scalar065_10)

theorem coefficient_0571_0071 :
    rowColumnCheck integerGrams directData pair0571 71 = true :=
  row_decoded_column integerGrams directData pair0571 pair0071 71 pair_query0071.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair0071 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0571 pair0071 9 13 1 5 0 0 0 0 0 pair_query0571.permutations pair_query0071.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0571 pair0071 571 71 4 1 11 1 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0571 pair_query0071 holo_map004 holo_dim1 holo_nums1 entry_holo1_0221 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 1 5 13
    68 1 11 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0604 ordered_query0348 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0461 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 5 1 13 64 1 21 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0608 ordered_query0080 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0841 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 13 1 5 9 64 1 11 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0872 ordered_query0344 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0471 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 5 1 9 68 1 31 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0876 ordered_query0076 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1241 (by decide +kernel) )) scalar065_10)

theorem coefficient_0571_0137 :
    rowColumnCheck integerGrams directData pair0571 137 = true :=
  row_decoded_column integerGrams directData pair0571 pair0137 137 pair_query0137.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair0137 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0571 pair0137 9 13 2 6 0 0 0 0 0 pair_query0571.permutations pair_query0137.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0571 pair0137 571 137 4 1 11 2 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0571 pair_query0137 holo_map004 holo_dim1 holo_nums1 entry_holo1_0222 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 2 6
    13 196 2 19 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0605 ordered_query0415 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0554 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 6 2 13 192 2 23 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0609 ordered_query0147 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0652 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 2 6 9 192 2 19 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0873 ordered_query0411 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0558 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 6 2 9 196 2 27 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0877 ordered_query0143 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0764 (by decide +kernel) )) scalar065_10)

theorem coefficient_0571_0202 :
    rowColumnCheck integerGrams directData pair0571 202 = true :=
  row_decoded_column integerGrams directData pair0571 pair0202 202 pair_query0202.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair0202 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0571 pair0202 9 13 3 7 0 0 0 0 0 pair_query0571.permutations pair_query0202.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0571 pair0202 571 202 4 1 11 3 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0571 pair_query0202 holo_map004 holo_dim1 holo_nums1 entry_holo1_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 3 7
    13 204 2 18 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0606 ordered_query0482 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0527 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 7 3 13 200 2 22 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0610 ordered_query0214 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0625 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 3 7 9 200 2 18 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0874 ordered_query0478 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0531 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 7 3 9 204 2 26 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0878 ordered_query0210 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0737 (by decide +kernel) )) scalar065_10)

theorem coefficient_0571_0512 :
    rowColumnCheck integerGrams directData pair0571 512 = true :=
  row_decoded_column integerGrams directData pair0571 pair0512 512 pair_query0512.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair0512 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0571 pair0512 9 13 8 12 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0571.permutations
    pair_query0512.permutations (row_hnum_of_cached_queries integerGrams directData pair0571 pair0512 571 512 4 1 11 10 20 1 1 (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1 pair_query0571
    pair_query0512 holo_map004 holo_dim1 holo_nums1 entry_holo1_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 8 12 13 8 1 12 3 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180)
    IntegerQuarticData.mixed1 ordered_query0611 ordered_query0817 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0483 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    12 8 13 12 2 21 20 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0615 ordered_query0549 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0608 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 8 12 9 12 2 25 24 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0879
    ordered_query0813 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0724 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 12 8 9 8 1 13 2 40 1 1
    (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0883 ordered_query0545 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0522
    (by decide +kernel) )) scalar065_11)

theorem coefficient_0571_0571 :
    rowColumnCheck integerGrams directData pair0571 571 = true :=
  row_decoded_column integerGrams directData pair0571 pair0571 571 pair_query0571.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair0571 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0571
    pair0571 9 13 9 13 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query0571.permutations pair_query0571.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0571 pair0571 571 571 4 1 11 11 20 1 1 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query0571 pair_query0571 holo_map004 holo_dim1
    holo_nums1 entry_holo1_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 13 13 0 0 9 13 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query0612
    ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0616 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 13 9 13 4 1 21 21 40 1
    1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query0616 ordered_query0616 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0861
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9 13 9 4 1 31 31 40 1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query0880 ordered_query0880 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 9 9 0 0 13 9 67 1 1 21570821950889853441101492190
    21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query0884 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0880 (by decide +kernel) ))
    scalar065_14)

theorem coefficient_0571_0629 :
    rowColumnCheck integerGrams directData pair0571 629 = true :=
  row_decoded_column integerGrams directData pair0571 pair0629 629 pair_query0629.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair0629 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0571 pair0629 9 13 10 14 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query0571.permutations
    pair_query0629.permutations (row_hnum_of_cached_queries integerGrams directData pair0571 pair0629 571 629 4 1 11 12 20 1 1 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query0571
    pair_query0629 holo_map004 holo_dim1 holo_nums1 entry_holo1_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 10 14 13 128 1 32 23 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query0613 ordered_query0951 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1303 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    14 10 13 132 2 23 22 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0617 ordered_query0683 mixed_map132 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0666 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 10 14 9 132 2 27 26 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query0881 ordered_query0947 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0782 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    14 10 9 128 1 33 22 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query0885 ordered_query0679 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1342 (by decide +kernel) )) scalar065_13)

theorem coefficient_0571_0686 :
    rowColumnCheck integerGrams directData pair0571 686 = true :=
  row_decoded_column integerGrams directData pair0571 pair0686 686 pair_query0686.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair0686 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0571 pair0686 9 13 11 15 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query0571.permutations
    pair_query0686.permutations (row_hnum_of_cached_queries integerGrams directData pair0571 pair0686 571 686 4 1 11 13 20 1 1 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query0571
    pair_query0686 holo_map004 holo_dim1 holo_nums1 entry_holo1_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 11 15 13 136 1 22 33 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query0614 ordered_query1018 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0913 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    15 11 13 140 2 22 23 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0618 ordered_query0750 mixed_map140 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0639 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 11 15 9 140 2 26 27 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query0882 ordered_query1014 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0755 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    15 11 9 136 1 23 32 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query0886 ordered_query0746 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0952 (by decide +kernel) )) scalar065_13)

theorem coefficient_0571_0956 :
    rowColumnCheck integerGrams directData pair0571 956 = true :=
  row_decoded_column integerGrams directData pair0571 pair0956 956 pair_query0956.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair0956 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0571 pair0956 9 13 16 20 0 0 0 0 0 pair_query0571.permutations pair_query0956.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0571 pair0956 571 956 4 1 11 4 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0571 pair_query0956 holo_map004 holo_dim1 holo_nums1 entry_holo1_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 16 20
    13 78 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0619 ordered_query1353 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 20 16 13 74 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0623 ordered_query1085 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 16 20 9 74 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0887 ordered_query1349 mixed_map074 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 20 16 9 78 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0891 ordered_query1081 mixed_map078
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_0571_1198 :
    rowColumnCheck integerGrams directData pair0571 1198 = true :=
  row_decoded_column integerGrams directData pair0571 pair1198 1198 pair_query1198.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair1198 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0571 pair1198 9 13 21 22 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0571.permutations
    pair_query1198.permutations (row_hnum_of_cached_queries integerGrams directData pair0571 pair1198 571 1198 4 1 11 14 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query0571
    pair_query1198 holo_map004 holo_dim1 holo_nums1 entry_holo1_0234 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 21 22 13 10 2 3 13 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query0624 ordered_query1487 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    22 21 13 14 3 5 12 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0625 ordered_query1420 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 21 22 9 14 3 6 13 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0892
    ordered_query1483 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 22 21 9 10 2 4 12 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0893 ordered_query1416 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0124
    (by decide +kernel) )) scalar065_12)

theorem coefficient_0571_1292 :
    rowColumnCheck integerGrams directData pair0571 1292 = true :=
  row_decoded_column integerGrams directData pair0571 pair1292 1292 pair_query1292.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair1292 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0571 pair1292 9 13 23 27 0 0 0 0 0 pair_query0571.permutations pair_query1292.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0571 pair1292 571 1292 4 1 11 5 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0571 pair_query1292 holo_map004 holo_dim1 holo_nums1 entry_holo1_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 23
    27 13 110 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0626 ordered_query1822 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 27 23 13 106 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0630 ordered_query1554 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 23 27 9 106 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0894 ordered_query1818 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 27 23 9 110 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0898 ordered_query1550 mixed_map110
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_0571_1499 :
    rowColumnCheck integerGrams directData pair0571 1499 = true :=
  row_decoded_column integerGrams directData pair0571 pair1499 1499 pair_query1499.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair1499 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0571 pair1499 9 13 28 29 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0571.permutations
    pair_query1499.permutations (row_hnum_of_cached_queries integerGrams directData pair0571 pair1499 571 1499 4 1 11 15 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query0571
    pair_query1499 holo_map004 holo_dim1 holo_nums1 entry_holo1_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 28 29 13 42 2 3 13 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query0631 ordered_query1956 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    29 28 13 46 3 5 12 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0632 ordered_query1889 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 28 29 9 46 3 6 13 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0899
    ordered_query1952 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 29 28 9 42 2 4 12 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0900 ordered_query1885 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0124
    (by decide +kernel) )) scalar065_12)

theorem coefficient_0571_1579 :
    rowColumnCheck integerGrams directData pair0571 1579 = true :=
  row_decoded_column integerGrams directData pair0571 pair1579 1579 pair_query1579.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair1579 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0571 pair1579 9 13 30 34 0 0 0 0 0 pair_query0571.permutations pair_query1579.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0571 pair1579 571 1579 4 1 11 6 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0571 pair_query1579 holo_map004 holo_dim1 holo_nums1 entry_holo1_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 30
    34 13 108 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0633 ordered_query2291 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 34 30 13 104 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0637 ordered_query2023 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 30 34 9 104 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0901 ordered_query2287 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 34 30 9 108 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0905 ordered_query2019 mixed_map108
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_0571_1751 :
    rowColumnCheck integerGrams directData pair0571 1751 = true :=
  row_decoded_column integerGrams directData pair0571 pair1751 1751 pair_query1751.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair1751 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0571 pair1751 9 13 35 36 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0571.permutations
    pair_query1751.permutations (row_hnum_of_cached_queries integerGrams directData pair0571 pair1751 571 1751 4 1 11 16 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query0571
    pair_query1751 holo_map004 holo_dim1 holo_nums1 entry_holo1_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 35 36 13 40 2 3 13 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query0638 ordered_query2425 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0097 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 36 35 13 44 3 5 12 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0639 ordered_query2358 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 35 36 9 44 3 6 13 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639)
    IntegerQuarticData.mixed3 ordered_query0906 ordered_query2421 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    36 35 9 40 2 4 12 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0907 ordered_query2354 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0124 (by decide +kernel) )) scalar065_12)

theorem coefficient_0571_1817 :
    rowColumnCheck integerGrams directData pair0571 1817 = true :=
  row_decoded_column integerGrams directData pair0571 pair1817 1817 pair_query1817.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair1817 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0571 pair1817 9 13 37 41 0 0 0 0 0 pair_query0571.permutations pair_query1817.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0571 pair1817 571 1817 4 1 11 7 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0571 pair_query1817 holo_map004 holo_dim1 holo_nums1 entry_holo1_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 37
    41 13 77 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0640 ordered_query2760 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 41 37 13 73 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0644 ordered_query2492 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 37 41 9 73 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0908 ordered_query2756 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 41 37 9 77 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0912 ordered_query2488 mixed_map077
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_0571_1954 :
    rowColumnCheck integerGrams directData pair0571 1954 = true :=
  row_decoded_column integerGrams directData pair0571 pair1954 1954 pair_query1954.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair1954 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0571 pair1954 9 13 42 43 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0571.permutations
    pair_query1954.permutations (row_hnum_of_cached_queries integerGrams directData pair0571 pair1954 571 1954 4 1 11 17 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query0571
    pair_query1954 holo_map004 holo_dim1 holo_nums1 entry_holo1_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 42 43 13 9 2 3 13 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query0645 ordered_query2894 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    43 42 13 13 3 5 12 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0646 ordered_query2827 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 42 43 9 13 3 6 13 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0913
    ordered_query2890 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 43 42 9 9 2 4 12 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0914 ordered_query2823 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0124
    (by decide +kernel) )) scalar065_12)

theorem coefficient_0571_2072 :
    rowColumnCheck integerGrams directData pair0571 2072 = true :=
  row_decoded_column integerGrams directData pair0571 pair2072 2072 pair_query2072.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair2072 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0571 pair2072 9 13 47 51 0 0 0 0 0 pair_query0571.permutations pair_query2072.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0571 pair2072 571 2072 4 1 11 8 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0571 pair_query2072 holo_map004 holo_dim1 holo_nums1 entry_holo1_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 47
    51 13 93 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0650 ordered_query3430 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 51 47 13 89 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0654 ordered_query3162 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 47 51 9 89 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0918 ordered_query3426 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 51 47 9 93 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0922 ordered_query3158 mixed_map093
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_0571_2159 :
    rowColumnCheck integerGrams directData pair0571 2159 = true :=
  row_decoded_column integerGrams directData pair0571 pair2159 2159 pair_query2159.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair2159 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0571 pair2159 9 13 52 53 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0571.permutations
    pair_query2159.permutations (row_hnum_of_cached_queries integerGrams directData pair0571 pair2159 571 2159 4 1 11 18 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query0571
    pair_query2159 holo_map004 holo_dim1 holo_nums1 entry_holo1_0238 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 52 53 13 25 2 3 13 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query0655 ordered_query3564 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    53 52 13 29 3 5 12 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0656 ordered_query3497 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 52 53 9 29 3 6 13 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0923
    ordered_query3560 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 53 52 9 25 2 4 12 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0924 ordered_query3493 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0124
    (by decide +kernel) )) scalar065_12)

theorem coefficient_0571_2227 :
    rowColumnCheck integerGrams directData pair0571 2227 = true :=
  row_decoded_column integerGrams directData pair0571 pair2227 2227 pair_query2227.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair2227 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0571 pair2227 9 13 57 61 0 0 0 0 0 pair_query0571.permutations pair_query2227.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0571 pair2227 571 2227 4 1 11 9 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0571 pair_query2227 holo_map004 holo_dim1 holo_nums1 entry_holo1_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 57
    61 13 92 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0660 ordered_query4100 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 61 57 13 88 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0664 ordered_query3832 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 57 61 9 88 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0928 ordered_query4096 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 61 57 9 92 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0932 ordered_query3828 mixed_map092
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_0571_2264 :
    rowColumnCheck integerGrams directData pair0571 2264 = true :=
  row_decoded_column integerGrams directData pair0571 pair2264 2264 pair_query2264.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair2264 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0571 pair2264 9 13 62 63 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0571.permutations
    pair_query2264.permutations (row_hnum_of_cached_queries integerGrams directData pair0571 pair2264 571 2264 4 1 11 19 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query0571
    pair_query2264 holo_map004 holo_dim1 holo_nums1 entry_holo1_0239 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 62 63 13 24 2 3 13 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query0665 ordered_query4234 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0097 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 63 62 13 28 3 5 12 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0666 ordered_query4167 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 62 63 9 28 3 6 13 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639)
    IntegerQuarticData.mixed3 ordered_query0933 ordered_query4230 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    63 62 9 24 2 4 12 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0934 ordered_query4163 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0124 (by decide +kernel) )) scalar065_12)

theorem coefficient_0572_0007 :
    rowColumnCheck integerGrams directData pair0572 7 = true :=
  row_decoded_column integerGrams directData pair0572 pair0007 7 pair_query0007.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0572 pair0007 23865452385123749400000000000 0 (-4) (43959003320686355992444273920 +
    (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0572
    pair0007 9 14 0 7 43959003320686355992444273920 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 pair_query0572.permutations pair_query0007.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0572 pair0007 572 7 132 2 13 0 14 (-1) 1 (-43959003320686355992444273920) 43959003320686355992444273920 _ _ IntegerQuarticData.holo2 pair_query0572 pair_query0007 holo_map132
    holo_dim2 holo_nums2 entry_holo2_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 0 7 14 76 2 17 23 28 1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
    ordered_query0603 ordered_query0483 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0499 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 7 0 14 200 2 22 0 28 1 1
    12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query0610 ordered_query0014 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0616
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 0 7 9 200 2 17 27 28 1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query0938 ordered_query0478 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0503 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 7 0 9 76 2 26 0 28 (-1) 1 (-12875701554952160401888931520)
    12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query0945 ordered_query0009 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0728 (by decide +kernel) )) scalar056_04)

theorem coefficient_0572_0072 :
    rowColumnCheck integerGrams directData pair0572 72 = true :=
  row_decoded_column integerGrams directData pair0572 pair0072 72 pair_query0072.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0572 pair0072 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0572 pair0072 9 14 1 6 0 0 0 0 0 pair_query0572.permutations pair_query0072.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0572 pair0072 572 72 132 2 13 9 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0572 pair_query0072 holo_map132 holo_dim2 holo_nums2 entry_holo2_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    9 1 6 14 68 1 11 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0604 ordered_query0416 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0462 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 6 1 14 192 2 23 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0609 ordered_query0081 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0653 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 1 6 9 192 2 18 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0939 ordered_query0411 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0530 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 6 1 9 68 1 32 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0944 ordered_query0076 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0572_0136 :
    rowColumnCheck integerGrams directData pair0572 136 = true :=
  row_decoded_column integerGrams directData pair0572 pair0136 136 pair_query0136.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0572 pair0136 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0572 pair0136 9 14 2 5 0 0 0 0 0 pair_query0572.permutations pair_query0136.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0572 pair0136 572 136 132 2 13 8 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0572 pair_query0136 holo_map132 holo_dim2 holo_nums2 entry_holo2_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    9 2 5 14 196 2 19 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0605 ordered_query0349 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0555 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 5 2 14 64 1 21 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0608 ordered_query0148 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0842 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 2 5 9 64 1 12 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0940 ordered_query0344 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0511 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 5 2 9 196 2 26 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0943 ordered_query0143 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0736 (by decide +kernel) )) scalar065_10)

theorem coefficient_0572_0199 :
    rowColumnCheck integerGrams directData pair0572 199 = true :=
  row_decoded_column integerGrams directData pair0572 pair0199 199 pair_query0199.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0572 pair0199 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0572 pair0199 9 14 3 4 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0572.permutations
    pair_query0199.permutations (row_hnum_of_cached_queries integerGrams directData pair0572 pair0199 572 199 132 2 13 1 14 (-1) 1 (-48757056057902854962638029692) 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0572
    pair_query0199 holo_map132 holo_dim2 holo_nums2 entry_holo2_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 3 4 14 204 2 18 20 28 (-1) (-1) (-36054716399599463140659507423)
    (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0606 ordered_query0282 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0524 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 4 3 14 72 2 21 9 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0607 ordered_query0215 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0597 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 3 4 9 72 2 18 24 28 1 (-1) 36054716399599463140659507423
    (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0941 ordered_query0277 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0528 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 4 3 9 204 2 25 9 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0942 ordered_query0210 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0709 (by decide +kernel) )) scalar056_12)

theorem coefficient_0572_0515 :
    rowColumnCheck integerGrams directData pair0572 515 = true :=
  row_decoded_column integerGrams directData pair0572 pair0515 515 pair_query0515.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0572 pair0515 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0572 pair0515 9 14 8 15 0 0 0 0 0 pair_query0572.permutations pair_query0515.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0572 pair0515 572 515 132 2 13 10 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0572 pair_query0515 holo_map132 holo_dim2 holo_nums2 entry_holo2_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    8 15 14 8 1 12 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0611 ordered_query1019 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0513 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 15 8 14 140 2 22 20 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0618 ordered_query0550 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0636 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 8 15 9 140 2 25 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0946 ordered_query1014 mixed_map140 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0727 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 15 8 9 8 1 23 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0953 ordered_query0545 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0922 (by decide +kernel) )) scalar065_10)

theorem coefficient_0572_0572 :
    rowColumnCheck integerGrams directData pair0572 572 = true :=
  row_decoded_column integerGrams directData pair0572 pair0572 572 pair_query0572.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0572 pair0572 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0572
    pair0572 9 14 9 14 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query0572.permutations pair_query0572.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0572 pair0572 572 572 132 2 13 13 14 (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query0572 pair_query0572 holo_map132
    holo_dim2 holo_nums2 entry_holo2_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 14 14 0 0 9 14 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query0612 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0617 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 14 9
    14 132 2 23 23 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query0617 ordered_query0617 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0667 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 9 14 9 132 2 26 26 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query0947
    ordered_query0947 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0754 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 9 9 0 0 14 9 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query0952 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_0947 (by decide +kernel) )) scalar056_15)

theorem coefficient_0572_0628 :
    rowColumnCheck integerGrams directData pair0572 628 = true :=
  row_decoded_column integerGrams directData pair0572 pair0628 628 pair_query0628.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0572 pair0628 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0572 pair0628 9 14 10 13 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query0572.permutations
    pair_query0628.permutations (row_hnum_of_cached_queries integerGrams directData pair0572 pair0628 572 628 132 2 13 12 14 (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2
    pair_query0572 pair_query0628 holo_map132 holo_dim2 holo_nums2 entry_holo2_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 10 13 14 128 1 32 33 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0613 ordered_query0885 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1313 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 13 10 14 4 1 21 22 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0616 ordered_query0684 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0862 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 10 13 9 4 1 32 31 40 1 1 (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0948 ordered_query0880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1311 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 13 10 9 128 1 23 22 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0951 ordered_query0679 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0942 (by decide +kernel) )) scalar056_11)

theorem coefficient_0572_0683 :
    rowColumnCheck integerGrams directData pair0572 683 = true :=
  row_decoded_column integerGrams directData pair0572 pair0683 683 pair_query0683.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0572 pair0683 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0572 pair0683 9 14 11 12 0 0 0 0 0 pair_query0572.permutations pair_query0683.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0572 pair0683 572 683 132 2 13 11 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0572 pair_query0683 holo_map132 holo_dim2 holo_nums2 entry_holo2_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    11 12 14 136 1 22 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0614 ordered_query0818 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0883 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 12 11 14 12 2 21 23 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0615 ordered_query0751 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0611 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 11 12 9 12 2 26 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0949 ordered_query0813 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0752 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 12 11 9 136 1 13 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0950 ordered_query0746
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0552 (by decide +kernel) )) scalar065_10)

theorem coefficient_0572_1103 :
    rowColumnCheck integerGrams directData pair0572 1103 = true :=
  row_decoded_column integerGrams directData pair0572 pair1103 1103 pair_query1103.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0572 pair1103 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0572 pair1103 9 14 19 20 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0572.permutations
    pair_query1103.permutations (row_hnum_of_cached_queries integerGrams directData pair0572 pair1103 572 1103 132 2 13 2 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0572
    pair_query1103 holo_map132 holo_dim2 holo_nums2 entry_holo2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 19 20 14 206 3 3 12 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0622 ordered_query1354 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 20 19 14 74 3 5 10 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0623 ordered_query1287 mixed_map074
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 19 20 9 74 3 3 13 18 1 (-1) 11852506673156797882089775920
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0957 ordered_query1349 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 20 19 9 206 3 6 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0958 ordered_query1282 mixed_map206
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_02)

theorem coefficient_0572_1418 :
    rowColumnCheck integerGrams directData pair0572 1418 = true :=
  row_decoded_column integerGrams directData pair0572 pair1418 1418 pair_query1418.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0572 pair1418 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0572 pair1418 9 14 26 27 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0572.permutations
    pair_query1418.permutations (row_hnum_of_cached_queries integerGrams directData pair0572 pair1418 572 1418 132 2 13 3 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0572
    pair_query1418 holo_map132 holo_dim2 holo_nums2 entry_holo2_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 26 27 14 238 3 3 12 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0629 ordered_query1823 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 27 26 14 106 3 5 10 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0630 ordered_query1756 mixed_map106
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 26 27 9 106 3 3 13 18 1 (-1) 11852506673156797882089775920
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0964 ordered_query1818 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 27 26 9 238 3 6 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0965 ordered_query1751 mixed_map238
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_02)

theorem coefficient_0572_1684 :
    rowColumnCheck integerGrams directData pair0572 1684 = true :=
  row_decoded_column integerGrams directData pair0572 pair1684 1684 pair_query1684.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0572 pair1684 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0572 pair1684 9 14 33 34 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0572.permutations
    pair_query1684.permutations (row_hnum_of_cached_queries integerGrams directData pair0572 pair1684 572 1684 132 2 13 4 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0572
    pair_query1684 holo_map132 holo_dim2 holo_nums2 entry_holo2_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 33 34 14 236 3 3 12 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0636 ordered_query2292 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 34 33 14 104 3 5 10 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0637 ordered_query2225 mixed_map104
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 33 34 9 104 3 3 13 18 1 (-1) 11852506673156797882089775920
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0971 ordered_query2287 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 34 33 9 236 3 6 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0972 ordered_query2220 mixed_map236
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_02)

theorem coefficient_0572_1901 :
    rowColumnCheck integerGrams directData pair0572 1901 = true :=
  row_decoded_column integerGrams directData pair0572 pair1901 1901 pair_query1901.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0572 pair1901 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0572 pair1901 9 14 40 41 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0572.permutations
    pair_query1901.permutations (row_hnum_of_cached_queries integerGrams directData pair0572 pair1901 572 1901 132 2 13 5 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0572
    pair_query1901 holo_map132 holo_dim2 holo_nums2 entry_holo2_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 40 41 14 205 3 3 12 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0643 ordered_query2761 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 41 40 14 73 3 5 10 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0644 ordered_query2694 mixed_map073
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 40 41 9 73 3 3 13 18 1 (-1) 11852506673156797882089775920
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0978 ordered_query2756 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 41 40 9 205 3 6 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0979 ordered_query2689 mixed_map205
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_02)

theorem coefficient_0572_2126 :
    rowColumnCheck integerGrams directData pair0572 2126 = true :=
  row_decoded_column integerGrams directData pair0572 pair2126 2126 pair_query2126.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0572 pair2126 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0572 pair2126 9 14 50 51 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0572.permutations
    pair_query2126.permutations (row_hnum_of_cached_queries integerGrams directData pair0572 pair2126 572 2126 132 2 13 6 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0572
    pair_query2126 holo_map132 holo_dim2 holo_nums2 entry_holo2_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 50 51 14 221 3 3 12 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0653 ordered_query3431 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 51 50 14 89 3 5 10 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0654 ordered_query3364 mixed_map089
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 50 51 9 89 3 3 13 18 1 (-1) 11852506673156797882089775920
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0988 ordered_query3426 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 51 50 9 221 3 6 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0989 ordered_query3359 mixed_map221
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_02)

theorem coefficient_0572_2251 :
    rowColumnCheck integerGrams directData pair0572 2251 = true :=
  row_decoded_column integerGrams directData pair0572 pair2251 2251 pair_query2251.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0572 pair2251 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0572 pair2251 9 14 60 61 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0572.permutations
    pair_query2251.permutations (row_hnum_of_cached_queries integerGrams directData pair0572 pair2251 572 2251 132 2 13 7 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0572
    pair_query2251 holo_map132 holo_dim2 holo_nums2 entry_holo2_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 60 61 14 220 3 3 12 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0663 ordered_query4101 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 61 60 14 88 3 5 10 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0664 ordered_query4034 mixed_map088
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 60 61 9 88 3 3 13 18 1 (-1) 11852506673156797882089775920
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0998 ordered_query4096 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 61 60 9 220 3 6 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0999 ordered_query4029 mixed_map220
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_02)

theorem coefficient_0573_0006 :
    rowColumnCheck integerGrams directData pair0573 6 = true :=
  row_decoded_column integerGrams directData pair0573 pair0006 6 pair_query0006.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0573 pair0006 23865452385123749400000000000 0 4 ((-43959003320686355992444273920) +
    ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0573 pair0006 9 15 0 6 (-43959003320686355992444273920) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) pair_query0573.permutations
    pair_query0006.permutations (row_hnum_of_cached_queries integerGrams directData pair0573 pair0006 573 6 140 2 12 0 14 (-1) 1 43959003320686355992444273920 (-43959003320686355992444273920) _ _ IntegerQuarticData.holo2 pair_query0573
    pair_query0006 holo_map140 holo_dim2 holo_nums2 entry_holo2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 0 6 15 76 2 17 22 28 1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query0603 ordered_query0417 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    6 0 15 192 2 23 0 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query0609 ordered_query0015 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0644 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 0 6 9 192 2 17 26 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query1005
    ordered_query0411 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0502 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 6 0 9 76 2 27 0 28 (-1) 1
    12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query1011 ordered_query0009 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0756
    (by decide +kernel) )) scalar056_10)

theorem coefficient_0573_0073 :
    rowColumnCheck integerGrams directData pair0573 73 = true :=
  row_decoded_column integerGrams directData pair0573 pair0073 73 pair_query0073.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0573 pair0073 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0573 pair0073 9 15 1 7 0 0 0 0 0 pair_query0573.permutations pair_query0073.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0573 pair0073 573 73 140 2 12 8 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0573 pair_query0073 holo_map140 holo_dim2 holo_nums2 entry_holo2_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    9 1 7 15 68 1 11 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0604 ordered_query0484 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0463 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 7 1 15 200 2 22 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0610 ordered_query0082 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0624 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 1 7 9 200 2 19 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1006 ordered_query0478 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0559 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7 1 9 68 1 33 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1012 ordered_query0076 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1321 (by decide +kernel) )) scalar065_10)

theorem coefficient_0573_0135 :
    rowColumnCheck integerGrams directData pair0573 135 = true :=
  row_decoded_column integerGrams directData pair0573 pair0135 135 pair_query0135.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0573 pair0135 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0573
    pair0135 9 15 2 4 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0573.permutations pair_query0135.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0573 pair0135 573 135 140 2 12 1 14 (-1) 1 48757056057902854962638029692 (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0573 pair_query0135 holo_map140
    holo_dim2 holo_nums2 entry_holo2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 2 4 15 196 2 19 20 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0605 ordered_query0283 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0552 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 4 2 15 72 2 21 8 28 (-1) 1
    (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0607 ordered_query0149 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0596
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 2 4 9 72 2 19 24 28 1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1007 ordered_query0277
    mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0556 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 4 2 9 196 2 25 8 28 (-1) (-1) 36054716399599463140659507423
    36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1009 ordered_query0143 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0708 (by decide +kernel) )) scalar056_00)

theorem coefficient_0573_0200 :
    rowColumnCheck integerGrams directData pair0573 200 = true :=
  row_decoded_column integerGrams directData pair0573 pair0200 200 pair_query0200.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0573 pair0200 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0573 pair0200 9 15 3 5 0 0 0 0 0 pair_query0573.permutations pair_query0200.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0573 pair0200 573 200 140 2 12 9 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0573 pair_query0200 holo_map140 holo_dim2 holo_nums2 entry_holo2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    9 3 5 15 204 2 18 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0606 ordered_query0350 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0526 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 5 3 15 64 1 21 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0608 ordered_query0216 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0843 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3 5 9 64 1 13 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1008 ordered_query0344 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 5 3 9 204 2 27 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1010 ordered_query0210 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0765 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
