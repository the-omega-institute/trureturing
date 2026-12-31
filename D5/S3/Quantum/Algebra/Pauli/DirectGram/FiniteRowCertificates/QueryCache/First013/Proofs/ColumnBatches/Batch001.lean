/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First013/Proofs/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First013/Proofs/ColumnBatches/Batch001.coefficient_0795_0264
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0795_0264 :
    rowColumnCheck integerGrams directData pair0795 264 = true :=
  row_decoded_column integerGrams directData pair0795 pair0264 264 pair_query0264.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0795 pair0264 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0795 pair0264 13 15 4 6 0 0 0 0 0 pair_query0795.permutations pair_query0264.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0795 pair0264 795 264 136 1 13 1 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0795 pair_query0264 holo_map136 holo_dim1 holo_nums1 entry_holo1_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    4 6 15 76 2 25 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0875 ordered_query0417 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0722 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 6 4 15 196 2 27 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0877 ordered_query0283 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0776 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 4 6 13 196 2 25 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1009 ordered_query0415 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0722 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 6 4 13 76 2 27 20 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1011 ordered_query0281
    mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0776 (by decide +kernel) )) scalar065_10)

theorem coefficient_0795_0327 :
    rowColumnCheck integerGrams directData pair0795 327 = true :=
  row_decoded_column integerGrams directData pair0795 pair0327 327 pair_query0327.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0795 pair0327 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0795 pair0327 13 15 5 7 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query0795.permutations
    pair_query0327.permutations (row_hnum_of_cached_queries integerGrams directData pair0795 pair0327 795 327 136 1 13 11 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query0795
    pair_query0327 holo_map136 holo_dim1 holo_nums1 entry_holo1_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 5 7 15 68 1 31 23 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query0876 ordered_query0484 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    7 5 15 204 2 26 22 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0878 ordered_query0350 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0750 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 5 7 13 204 2 27 23 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1010
    ordered_query0482 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0779 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7 5 13 68 1 33 21 40 (-1) (-1)
    22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query1012 ordered_query0348 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1341
    (by decide +kernel) )) scalar065_13)

theorem coefficient_0795_0510 :
    rowColumnCheck integerGrams directData pair0795 510 = true :=
  row_decoded_column integerGrams directData pair0795 pair0510 510 pair_query0510.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0795 pair0510 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0795 pair0510 13 15 8 10 0 0 0 0 0 pair_query0795.permutations pair_query0510.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0795 pair0510 795 510 136 1 13 2 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0795 pair_query0510 holo_map136 holo_dim1 holo_nums1 entry_holo1_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    8 10 15 12 2 25 22 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0879 ordered_query0685 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0722 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 10 8 15 132 2 27 20 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0881 ordered_query0551 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0776 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 8 10 13 132 2 25 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1013 ordered_query0683 mixed_map132 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0722 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 10 8 13 12 2 27 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1015 ordered_query0549 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0776 (by decide +kernel) )) scalar065_10)

theorem coefficient_0795_0569 :
    rowColumnCheck integerGrams directData pair0795 569 = true :=
  row_decoded_column integerGrams directData pair0795 pair0569 569 pair_query0569.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0795 pair0569 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0795 pair0569 13 15 9 11 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query0795.permutations
    pair_query0569.permutations (row_hnum_of_cached_queries integerGrams directData pair0795 pair0569 795 569 136 1 13 12 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query0795
    pair_query0569 holo_map136 holo_dim1 holo_nums1 entry_holo1_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9 11 15 4 1 31 23 40 1 1 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query0880 ordered_query0752 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    11 9 15 140 2 26 22 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0882 ordered_query0618 mixed_map140 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0750 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 9 11 13 140 2 27 23 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query1014 ordered_query0750 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0779 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    11 9 13 4 1 33 21 40 1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query1016 ordered_query0616 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1341 (by decide +kernel) )) scalar065_13)

theorem coefficient_0795_0740 :
    rowColumnCheck integerGrams directData pair0795 740 = true :=
  row_decoded_column integerGrams directData pair0795 pair0740 740 pair_query0740.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0795 pair0740 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0795 pair0740 13 15 12 14 0 0 0 0 0 pair_query0795.permutations pair_query0740.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0795 pair0740 795 740 136 1 13 3 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0795 pair_query0740 holo_map136 holo_dim1 holo_nums1 entry_holo1_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    12 14 15 8 1 13 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0883 ordered_query0953 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0543 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 14 12 15 128 1 33 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0885 ordered_query0819 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12 14 13 128 1 13 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1017 ordered_query0951 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 14 12 13 8 1 33 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1019
    ordered_query0817 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1323 (by decide +kernel) )) scalar065_10)

theorem coefficient_0795_0795 :
    rowColumnCheck integerGrams directData pair0795 795 = true :=
  row_decoded_column integerGrams directData pair0795 pair0795 795 pair_query0795.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0795 pair0795 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0795
    pair0795 13 15 13 15 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query0795.permutations pair_query0795.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0795 pair0795 795 795 136 1 13 13 20 (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query0795 pair_query0795 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 15 15 0 0 13 15 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query0884 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0886 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 15
    13 15 136 1 23 23 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query0886 ordered_query0886 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0943 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 13 15 13 136 1 33 33 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query1018
    ordered_query1018 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1353 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 13 13 0 0 15 13 67 1 1
    21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query1020 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1018 (by decide +kernel) )) scalar065_14)

theorem coefficient_0795_0954 :
    rowColumnCheck integerGrams directData pair0795 954 = true :=
  row_decoded_column integerGrams directData pair0795 pair0954 954 pair_query0954.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0795 pair0954 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0795 pair0954 13 15 16 18 0 0 0 0 0 pair_query0795.permutations pair_query0954.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0795 pair0954 795 954 136 1 13 4 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0795 pair_query0954 holo_map136 holo_dim1 holo_nums1 entry_holo1_0264 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    16 18 15 74 3 2 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0887 ordered_query1221 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 18 16 15 194 3 4 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0889 ordered_query1087 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 16 18 13 194 3 2 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1021 ordered_query1219 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 18 16 13 74 3 4 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1023 ordered_query1085 mixed_map074
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) )) scalar065_10)

theorem coefficient_0795_1005 :
    rowColumnCheck integerGrams directData pair0795 1005 = true :=
  row_decoded_column integerGrams directData pair0795 pair1005 1005 pair_query1005.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0795 pair1005 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0795 pair1005 13 15 17 19 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0795.permutations
    pair_query1005.permutations (row_hnum_of_cached_queries integerGrams directData pair0795 pair1005 795 1005 136 1 13 14 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0795 pair_query1005 holo_map136 holo_dim1 holo_nums1 entry_holo1_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 17 19 15 66 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0888 ordered_query1288 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 19 17 15 202 3 3 9 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0890 ordered_query1154 mixed_map202
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 17 19 13 202 3 4 10 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1022 ordered_query1286 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0082 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 19 17 13 66 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1024 ordered_query1152 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_0795_1290 :
    rowColumnCheck integerGrams directData pair0795 1290 = true :=
  row_decoded_column integerGrams directData pair0795 pair1290 1290 pair_query1290.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0795 pair1290 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0795 pair1290 13 15 23 25 0 0 0 0 0 pair_query0795.permutations pair_query1290.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0795 pair1290 795 1290 136 1 13 5 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0795 pair_query1290 holo_map136 holo_dim1 holo_nums1 entry_holo1_0265 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    13 23 25 15 106 3 2 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0894 ordered_query1690 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 25 23 15 226 3 4 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0896 ordered_query1556 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 23 25 13 226 3 2 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1028 ordered_query1688 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 25 23 13 106 3 4 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1030 ordered_query1554 mixed_map106
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) )) scalar065_10)

theorem coefficient_0795_1334 :
    rowColumnCheck integerGrams directData pair0795 1334 = true :=
  row_decoded_column integerGrams directData pair0795 pair1334 1334 pair_query1334.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0795 pair1334 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0795 pair1334 13 15 24 26 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0795.permutations
    pair_query1334.permutations (row_hnum_of_cached_queries integerGrams directData pair0795 pair1334 795 1334 136 1 13 15 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0795 pair_query1334 holo_map136 holo_dim1 holo_nums1 entry_holo1_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 24 26 15 98 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0895 ordered_query1757 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 26 24 15 234 3 3 9 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0897 ordered_query1623 mixed_map234
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 24 26 13 234 3 4 10 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1029 ordered_query1755 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0082 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 26 24 13 98 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1031 ordered_query1621 mixed_map098
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_0795_1577 :
    rowColumnCheck integerGrams directData pair0795 1577 = true :=
  row_decoded_column integerGrams directData pair0795 pair1577 1577 pair_query1577.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0795 pair1577 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0795 pair1577 13 15 30 32 0 0 0 0 0 pair_query0795.permutations pair_query1577.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0795 pair1577 795 1577 136 1 13 6 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0795 pair_query1577 holo_map136 holo_dim1 holo_nums1 entry_holo1_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    13 30 32 15 104 3 2 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0901 ordered_query2159 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 32 30 15 224 3 4 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0903 ordered_query2025 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 30 32 13 224 3 2 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1035 ordered_query2157 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 32 30 13 104 3 4 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1037 ordered_query2023 mixed_map104
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) )) scalar065_10)

theorem coefficient_0795_1614 :
    rowColumnCheck integerGrams directData pair0795 1614 = true :=
  row_decoded_column integerGrams directData pair0795 pair1614 1614 pair_query1614.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0795 pair1614 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0795 pair1614 13 15 31 33 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0795.permutations
    pair_query1614.permutations (row_hnum_of_cached_queries integerGrams directData pair0795 pair1614 795 1614 136 1 13 16 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0795 pair_query1614 holo_map136 holo_dim1 holo_nums1 entry_holo1_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 31 33 15 96 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0902 ordered_query2226 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 33 31 15 232 3 3 9 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0904 ordered_query2092 mixed_map232
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 31 33 13 232 3 4 10 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1036 ordered_query2224 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0082 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 33 31 13 96 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1038 ordered_query2090
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_0795_1815 :
    rowColumnCheck integerGrams directData pair0795 1815 = true :=
  row_decoded_column integerGrams directData pair0795 pair1815 1815 pair_query1815.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0795 pair1815 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0795 pair1815 13 15 37 39 0 0 0 0 0 pair_query0795.permutations pair_query1815.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0795 pair1815 795 1815 136 1 13 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0795 pair_query1815 holo_map136 holo_dim1 holo_nums1 entry_holo1_0267 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    13 37 39 15 73 3 2 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0908 ordered_query2628 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 39 37 15 193 3 4 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0910 ordered_query2494 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 37 39 13 193 3 2 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1042 ordered_query2626 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 39 37 13 73 3 4 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1044 ordered_query2492 mixed_map073
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) )) scalar065_10)

theorem coefficient_0795_1845 :
    rowColumnCheck integerGrams directData pair0795 1845 = true :=
  row_decoded_column integerGrams directData pair0795 pair1845 1845 pair_query1845.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0795 pair1845 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0795 pair1845 13 15 38 40 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0795.permutations
    pair_query1845.permutations (row_hnum_of_cached_queries integerGrams directData pair0795 pair1845 795 1845 136 1 13 17 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0795 pair_query1845 holo_map136 holo_dim1 holo_nums1 entry_holo1_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 38 40 15 65 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0909 ordered_query2695 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 40 38 15 201 3 3 9 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0911 ordered_query2561 mixed_map201
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 38 40 13 201 3 4 10 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1043 ordered_query2693 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0082 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 40 38 13 65 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1045 ordered_query2559 mixed_map065
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_0795_2070 :
    rowColumnCheck integerGrams directData pair0795 2070 = true :=
  row_decoded_column integerGrams directData pair0795 pair2070 2070 pair_query2070.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0795 pair2070 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0795 pair2070 13 15 47 49 0 0 0 0 0 pair_query0795.permutations pair_query2070.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0795 pair2070 795 2070 136 1 13 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0795 pair_query2070 holo_map136 holo_dim1 holo_nums1 entry_holo1_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    13 47 49 15 89 3 2 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0918 ordered_query3298 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 49 47 15 209 3 4 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0920 ordered_query3164 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 47 49 13 209 3 2 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1052 ordered_query3296 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 49 47 13 89 3 4 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1054 ordered_query3162 mixed_map089
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) )) scalar065_10)

theorem coefficient_0795_2090 :
    rowColumnCheck integerGrams directData pair0795 2090 = true :=
  row_decoded_column integerGrams directData pair0795 pair2090 2090 pair_query2090.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0795 pair2090 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0795 pair2090 13 15 48 50 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0795.permutations
    pair_query2090.permutations (row_hnum_of_cached_queries integerGrams directData pair0795 pair2090 795 2090 136 1 13 18 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0795 pair_query2090 holo_map136 holo_dim1 holo_nums1 entry_holo1_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 48 50 15 81 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0919 ordered_query3365 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 50 48 15 217 3 3 9 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0921 ordered_query3231 mixed_map217
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 48 50 13 217 3 4 10 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1053 ordered_query3363 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0082 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 50 48 13 81 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1055 ordered_query3229 mixed_map081
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_0795_2225 :
    rowColumnCheck integerGrams directData pair0795 2225 = true :=
  row_decoded_column integerGrams directData pair0795 pair2225 2225 pair_query2225.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0795 pair2225 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0795 pair2225 13 15 57 59 0 0 0 0 0 pair_query0795.permutations pair_query2225.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0795 pair2225 795 2225 136 1 13 9 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0795 pair_query2225 holo_map136 holo_dim1 holo_nums1 entry_holo1_0269 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    13 57 59 15 88 3 2 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0928 ordered_query3968 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 59 57 15 208 3 4 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0930 ordered_query3834 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 57 59 13 208 3 2 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1062 ordered_query3966 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 59 57 13 88 3 4 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1064 ordered_query3832 mixed_map088
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) )) scalar065_10)

theorem coefficient_0795_2235 :
    rowColumnCheck integerGrams directData pair0795 2235 = true :=
  row_decoded_column integerGrams directData pair0795 pair2235 2235 pair_query2235.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0795 pair2235 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0795 pair2235 13 15 58 60 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0795.permutations
    pair_query2235.permutations (row_hnum_of_cached_queries integerGrams directData pair0795 pair2235 795 2235 136 1 13 19 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0795 pair_query2235 holo_map136 holo_dim1 holo_nums1 entry_holo1_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 58 60 15 80 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0929 ordered_query4035 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 60 58 15 216 3 3 9 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0931 ordered_query3901 mixed_map216
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 58 60 13 216 3 4 10 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1063 ordered_query4033 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0082 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 60 58 13 80 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1065 ordered_query3899
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_0796_0088 :
    rowColumnCheck integerGrams directData pair0796 88 = true :=
  row_decoded_column integerGrams directData pair0796 pair0088 88 pair_query0088.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0796 pair0088 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0796
    pair0088 13 16 1 22 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0796.permutations pair_query0088.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0796 pair0088 796 88 74 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0796 pair_query0088 holo_map074
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 1 22 16 64 1 11 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0872 ordered_query1490 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0454 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 22 1 16 10 2 4 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0893 ordered_query0083 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0113 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 16 1 22 13 10 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1073 ordered_query1487 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 22 1 13 64 1 4 1 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1094 ordered_query0080 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0161 (by decide +kernel) )) scalar036_02)

theorem coefficient_0796_0341 :
    rowColumnCheck integerGrams directData pair0796 341 = true :=
  row_decoded_column integerGrams directData pair0796 pair0341 341 pair_query0341.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0796 pair0341 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0796 pair0341 13 16 5 21 0 0 0 0 0 pair_query0796.permutations pair_query0341.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0796 pair0341 796 341 74 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0796 pair_query0341 holo_map074 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 5
    21 16 68 1 31 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0876 ordered_query1423 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1254 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 21 5 16 14 3 6 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0892 ordered_query0351 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 5 21 13 14 3 7 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1077 ordered_query1420 mixed_map014 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 21 5 13 68 1 4 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1093 ordered_query0348 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0181 (by decide +kernel) )) scalar065_10)

theorem coefficient_0796_0578 :
    rowColumnCheck integerGrams directData pair0796 578 = true :=
  row_decoded_column integerGrams directData pair0796 pair0578 578 pair_query0578.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0796 pair0578 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0796 pair0578 13 16 9 20 0 0 0 0 0 pair_query0796.permutations pair_query0578.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0796 pair0578 796 578 74 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0796 pair_query0578 holo_map074 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9
    20 16 4 1 31 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0880 ordered_query1356 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1254 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 20 9 16 78 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0891 ordered_query0619 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0110
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 9 20 13 78 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1081 ordered_query1353 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 20 9 13 4 1 4 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1092 ordered_query0616 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0181 (by decide +kernel) )) scalar065_10)

theorem coefficient_0796_0743 :
    rowColumnCheck integerGrams directData pair0796 743 = true :=
  row_decoded_column integerGrams directData pair0796 pair0743 743 pair_query0743.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0796 pair0743 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0796
    pair0743 13 16 12 17 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0796.permutations pair_query0743.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0796 pair0743 796 743 74 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0796 pair_query0743 holo_map074
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 12 17 16 8 1 13 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0883 ordered_query1155 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0534 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 17 12 16 66 2 2 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0888 ordered_query0820 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0057 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 16 12 17 13 66 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1084 ordered_query1152 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 17 12 13 8 1 4 3 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1089 ordered_query0817 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0163 (by decide +kernel) )) scalar036_02)

theorem coefficient_0796_0796 :
    rowColumnCheck integerGrams directData pair0796 796 = true :=
  row_decoded_column integerGrams directData pair0796 pair0796 796 pair_query0796.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0796 pair0796 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0796 pair0796 13 16 13 16 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0796.permutations
    pair_query0796.permutations (row_hnum_of_cached_queries integerGrams directData pair0796 pair0796 796 796 74 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0796
    pair_query0796 holo_map074 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 16 16 0 0 13 16 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0884 ordered_query1088 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0887 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 16 13 16 74 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0887 ordered_query0887 mixed_map074 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 13 16 13 74 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query1085 ordered_query1085 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    16 13 13 0 0 16 13 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1088 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1085 (by decide +kernel) )) scalar036_03)

theorem coefficient_0796_0852 :
    rowColumnCheck integerGrams directData pair0796 852 = true :=
  row_decoded_column integerGrams directData pair0796 pair0852 852 pair_query0852.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0796 pair0852 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0796 pair0852 13 16 14 19 0 0 0 0 0 pair_query0796.permutations pair_query0852.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0796 pair0852 796 852 74 3 2 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0796 pair_query0852 holo_map074 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 14 19
    16 128 1 33 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0885 ordered_query1289 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1334 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 19 14 16 202 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0890 ordered_query0954 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 14 19 13 202 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1086 ordered_query1286 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 19 14 13 128 1 4 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1091 ordered_query0951
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0183 (by decide +kernel) )) scalar065_10)

theorem coefficient_0796_0903 :
    rowColumnCheck integerGrams directData pair0796 903 = true :=
  row_decoded_column integerGrams directData pair0796 pair0903 903 pair_query0903.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0796 pair0903 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0796 pair0903 13 16 15 18 0 0 0 0 0 pair_query0796.permutations pair_query0903.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0796 pair0903 796 903 74 3 2 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0796 pair_query0903 holo_map074 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 15 18
    16 136 1 23 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0886 ordered_query1222 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0934 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 18 15 16 194 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0889 ordered_query1021 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 15 18 13 194 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1087 ordered_query1219 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 18 15 13 136 1 4 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1090 ordered_query1018
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0193 (by decide +kernel) )) scalar065_10)

theorem coefficient_0796_1344 :
    rowColumnCheck integerGrams directData pair0796 1344 = true :=
  row_decoded_column integerGrams directData pair0796 pair1344 1344 pair_query1344.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0796 pair1344 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0796 pair1344 13 16 24 36 0 0 0 0 0 pair_query0796.permutations pair_query1344.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0796 pair1344 796 1344 74 3 2 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0796 pair_query1344 holo_map074 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 24
    36 16 98 2 2 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0895 ordered_query2428 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0081 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 36 24 16 40 2 4 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0907 ordered_query1624 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 24 36 13 40 2 24 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1096 ordered_query2425
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 36 24 13 98 2 20 11 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query1108 ordered_query1621 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) )) scalar065_10)

theorem coefficient_0796_1539 :
    rowColumnCheck integerGrams directData pair0796 1539 = true :=
  row_decoded_column integerGrams directData pair0796 pair1539 1539 pair_query1539.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0796 pair1539 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0796 pair1539 13 16 29 31 0 0 0 0 0 pair_query0796.permutations pair_query1539.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0796 pair1539 796 1539 74 3 2 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0796 pair_query1539 holo_map074 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 29
    31 16 42 2 4 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0900 ordered_query2093 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 31 29 16 96 2 2 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0902 ordered_query1959 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 29 31 13 96 2 24 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1101 ordered_query2090
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 31 29 13 42 2 20 13 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query1103 ordered_query1956 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) )) scalar065_10)

theorem coefficient_0797_0022 :
    rowColumnCheck integerGrams directData pair0797 22 = true :=
  row_decoded_column integerGrams directData pair0797 pair0022 22 pair_query0022.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0797 pair0022 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0797 pair0022 13 17 0 22 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0797.permutations
    pair_query0022.permutations (row_hnum_of_cached_queries integerGrams directData pair0797 pair0022 797 22 66 2 2 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0797
    pair_query0022 holo_map066 holo_dim2 holo_nums2 entry_holo2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 0 22 17 72 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0871 ordered_query1491 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    22 0 17 10 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0893 ordered_query0017 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 0 22 13 10 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query1139
    ordered_query1487 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 22 0 13 72 2 2 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1161 ordered_query0013 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0056
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0797_0279 :
    rowColumnCheck integerGrams directData pair0797 279 = true :=
  row_decoded_column integerGrams directData pair0797 pair0279 279 pair_query0279.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0797 pair0279 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0797 pair0279 13 17 4 21 0 0 0 0 0 pair_query0797.permutations pair_query0279.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0797 pair0279 797 279 66 2 2 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0797 pair_query0279 holo_map066 holo_dim2 holo_nums2 entry_holo2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 4
    21 17 76 2 25 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0875 ordered_query1424 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 21 4 17 14 3 6 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0892 ordered_query0285 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 4 21 13 14 3 8 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1143 ordered_query1420 mixed_map014 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 21 4 13 76 2 2 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1160 ordered_query0281 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0076 (by decide +kernel) )) scalar065_10)

theorem coefficient_0797_0520 :
    rowColumnCheck integerGrams directData pair0797 520 = true :=
  row_decoded_column integerGrams directData pair0797 pair0520 520 pair_query0520.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0797 pair0520 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0797 pair0520 13 17 8 20 0 0 0 0 0 pair_query0797.permutations pair_query0520.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0797 pair0520 797 520 66 2 2 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0797 pair_query0520 holo_map066 holo_dim2 holo_nums2 entry_holo2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 8
    20 17 12 2 25 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0879 ordered_query1357 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 20 8 17 78 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0891 ordered_query0553 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 8 20 13 78 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1147 ordered_query1353 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 20 8 13 12 2 2 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1159 ordered_query0549 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0076 (by decide +kernel) )) scalar065_10)

theorem coefficient_0797_0742 :
    rowColumnCheck integerGrams directData pair0797 742 = true :=
  row_decoded_column integerGrams directData pair0797 pair0742 742 pair_query0742.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0797 pair0742 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0797 pair0742 13 17 12 16 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0797.permutations
    pair_query0742.permutations (row_hnum_of_cached_queries integerGrams directData pair0797 pair0742 797 742 66 2 2 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0797
    pair_query0742 holo_map066 holo_dim2 holo_nums2 entry_holo2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 12 16 17 8 1 13 4 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0883 ordered_query1089 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0524 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    16 12 17 74 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0887 ordered_query0821 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 12 16 13 74 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1151
    ordered_query1085 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 16 12 13 8 1 14 3 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1155 ordered_query0817 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0563
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0797_0797 :
    rowColumnCheck integerGrams directData pair0797 797 = true :=
  row_decoded_column integerGrams directData pair0797 pair0797 797 pair_query0797.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0797 pair0797 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0797
    pair0797 13 17 13 17 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0797.permutations pair_query0797.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0797 pair0797 797 797 66 2 2 2 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0797 pair_query0797 holo_map066 holo_dim2
    holo_nums2 entry_holo2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 17 17 0 0 13 17 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0884
    ordered_query1156 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0888 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 17 13 17 66 2 2 2 28
    1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0888 ordered_query0888 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0058
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 13 17 13 66 2 11 11 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1152 ordered_query1152
    mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 17 13 13 0 0 17 13 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1156 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1152 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0797_0851 :
    rowColumnCheck integerGrams directData pair0797 851 = true :=
  row_decoded_column integerGrams directData pair0797 pair0851 851 pair_query0851.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0797 pair0851 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0797 pair0851 13 17 14 18 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0797.permutations
    pair_query0851.permutations (row_hnum_of_cached_queries integerGrams directData pair0797 pair0851 797 851 66 2 2 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0797
    pair_query0851 holo_map066 holo_dim2 holo_nums2 entry_holo2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 14 18 17 128 1 33 24 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0885 ordered_query1223 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1344 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 18 14 17 194 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0889 ordered_query0955 mixed_map194
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 14 18 13 194 3 10 9 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1153 ordered_query1219 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 18 14 13 128 1 34 23 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1157 ordered_query0951 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1383 (by decide +kernel) )) scalar063_00)

theorem coefficient_0797_0904 :
    rowColumnCheck integerGrams directData pair0797 904 = true :=
  row_decoded_column integerGrams directData pair0797 pair0904 904 pair_query0904.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0797 pair0904 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0797 pair0904 13 17 15 19 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0797.permutations
    pair_query0904.permutations (row_hnum_of_cached_queries integerGrams directData pair0797 pair0904 797 904 66 2 2 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0797
    pair_query0904 holo_map066 holo_dim2 holo_nums2 entry_holo2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 15 19 17 136 1 23 34 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0886 ordered_query1290 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0954 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 19 15 17 202 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0890 ordered_query1022 mixed_map202
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 15 19 13 202 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1154 ordered_query1286 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 19 15 13 136 1 24 33 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1158 ordered_query1018 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0993 (by decide +kernel) )) scalar063_00)

theorem coefficient_0797_1301 :
    rowColumnCheck integerGrams directData pair0797 1301 = true :=
  row_decoded_column integerGrams directData pair0797 pair1301 1301 pair_query1301.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0797 pair1301 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0797 pair1301 13 17 23 36 0 0 0 0 0 pair_query0797.permutations pair_query1301.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0797 pair1301 797 1301 66 2 2 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0797 pair_query1301 holo_map066 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 23
    36 17 106 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0894 ordered_query2429 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 36 23 17 40 2 4 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0907 ordered_query1558 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 23 36 13 40 2 25 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1162 ordered_query2425
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 36 23 13 106 3 14 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1175 ordered_query1554 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_0797_1466 :
    rowColumnCheck integerGrams directData pair0797 1466 = true :=
  row_decoded_column integerGrams directData pair0797 pair1466 1466 pair_query1466.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0797 pair1466 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0797 pair1466 13 17 27 35 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0797.permutations
    pair_query1466.permutations (row_hnum_of_cached_queries integerGrams directData pair0797 pair1466 797 1466 66 2 2 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0797
    pair_query1466 holo_map066 holo_dim2 holo_nums2 entry_holo2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 27 35 17 110 3 6 17 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0898 ordered_query2362 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 35 27 17 44 3 6 15 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0906 ordered_query1826 mixed_map044
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 27 35 13 44 3 16 12 18 (-1) 1 11852506673156797882089775920
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1166 ordered_query2358 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 35 27 13 110 3 14 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1174 ordered_query1822 mixed_map110
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) )) scalar063_02)

theorem coefficient_0797_1504 :
    rowColumnCheck integerGrams directData pair0797 1504 = true :=
  row_decoded_column integerGrams directData pair0797 pair1504 1504 pair_query1504.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0797 pair1504 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0797
    pair1504 13 17 28 34 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0797.permutations pair_query1504.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0797 pair1504 797 1504 66 2 2 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0797 pair_query1504 holo_map066
    holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 28 34 17 46 3 6 17 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0899 ordered_query2295 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 34 28 17 108 3 6 15 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0905 ordered_query1893 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 28 34 13 108 3 16 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1167 ordered_query2291
    mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 34 28 13 46 3 14 12 18 (-1) 1
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1173 ordered_query1889 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0797_1538 :
    rowColumnCheck integerGrams directData pair0797 1538 = true :=
  row_decoded_column integerGrams directData pair0797 pair1538 1538 pair_query1538.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0797 pair1538 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0797 pair1538 13 17 29 30 0 0 0 0 0 pair_query0797.permutations pair_query1538.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0797 pair1538 797 1538 66 2 2 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0797 pair_query1538 holo_map066 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 29
    30 17 42 2 4 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0900 ordered_query2027 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 30 29 17 104 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0901 ordered_query1960 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 29 30 13 104 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1168 ordered_query2023 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 30 29 13 42 2 21 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1169 ordered_query1956
    mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) )) scalar065_10)

theorem coefficient_0797_1979 :
    rowColumnCheck integerGrams directData pair0797 1979 = true :=
  row_decoded_column integerGrams directData pair0797 pair1979 1979 pair_query1979.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0797 pair1979 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0797 pair1979 13 17 43 44 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0797.permutations
    pair_query1979.permutations (row_hnum_of_cached_queries integerGrams directData pair0797 pair1979 797 1979 66 2 2 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0797
    pair_query1979 holo_map066 holo_dim2 holo_nums2 entry_holo2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 43 44 17 9 2 4 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0914 ordered_query2965 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    44 43 17 75 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0915 ordered_query2898 mixed_map075 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 43 44 13 75 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1182
    ordered_query2961 mixed_map075 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 44 43 13 9 2 5 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1183 ordered_query2894 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0153
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0797_2174 :
    rowColumnCheck integerGrams directData pair0797 2174 = true :=
  row_decoded_column integerGrams directData pair0797 pair2174 2174 pair_query2174.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0797 pair2174 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0797 pair2174 13 17 53 54 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0797.permutations
    pair_query2174.permutations (row_hnum_of_cached_queries integerGrams directData pair0797 pair2174 797 2174 66 2 2 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0797
    pair_query2174 holo_map066 holo_dim2 holo_nums2 entry_holo2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 53 54 17 25 2 4 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0924 ordered_query3635 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    54 53 17 91 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0925 ordered_query3568 mixed_map091 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 53 54 13 91 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1192
    ordered_query3631 mixed_map091 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 54 53 13 25 2 5 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1193 ordered_query3564 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0153
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0797_2269 :
    rowColumnCheck integerGrams directData pair0797 2269 = true :=
  row_decoded_column integerGrams directData pair0797 pair2269 2269 pair_query2269.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0797 pair2269 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0797 pair2269 13 17 63 64 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0797.permutations
    pair_query2269.permutations (row_hnum_of_cached_queries integerGrams directData pair0797 pair2269 797 2269 66 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0797
    pair_query2269 holo_map066 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 63 64 17 24 2 4 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0934 ordered_query4305 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0126 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 64 63 17 90 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0935 ordered_query4238 mixed_map090 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 63 64 13 90 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query1202 ordered_query4301 mixed_map090 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    64 63 13 24 2 5 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1203 ordered_query4234 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0153 (by decide +kernel) )) scalar063_05)

theorem coefficient_0798_0217 :
    rowColumnCheck integerGrams directData pair0798 217 = true :=
  row_decoded_column integerGrams directData pair0798 pair0217 217 pair_query0217.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0798 pair0217 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0798 pair0217 13 18 3 22 0 0 0 0 0 pair_query0798.permutations pair_query0217.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0798 pair0217 798 217 194 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0798 pair_query0217 holo_map194 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 3
    22 18 200 2 18 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0874 ordered_query1492 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 22 3 18 10 2 4 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0893 ordered_query0219 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 3 22 13 10 2 18 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1209 ordered_query1487 mixed_map010 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 22 3 13 200 2 2 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1228 ordered_query0214 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0065 (by decide +kernel) )) scalar065_10)

theorem coefficient_0798_0462 :
    rowColumnCheck integerGrams directData pair0798 462 = true :=
  row_decoded_column integerGrams directData pair0798 pair0462 462 pair_query0462.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0798 pair0462 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0798
    pair0462 13 18 7 21 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0798.permutations pair_query0462.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0798 pair0462 798 462 194 3 4 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0798 pair_query0462
    holo_map194 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 7 21 18 204 2 26 11 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0878 ordered_query1425 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0739 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    21 7 18 14 3 6 4 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0892 ordered_query0487 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 7 21 13 14 3 9 12 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1213
    ordered_query1420 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 21 7 13 204 2 2 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1227 ordered_query0482 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0079
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0798_0691 :
    rowColumnCheck integerGrams directData pair0798 691 = true :=
  row_decoded_column integerGrams directData pair0798 pair0691 691 pair_query0691.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0798 pair0691 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0798 pair0691 13 18 11 20 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0798.permutations
    pair_query0691.permutations (row_hnum_of_cached_queries integerGrams directData pair0798 pair0691 798 691 194 3 4 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0798
    pair_query0691 holo_map194 holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 11 20 18 140 2 26 11 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0882 ordered_query1358 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0739 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    20 11 18 78 3 6 4 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0891 ordered_query0755 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 11 20 13 78 3 9 12 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1217
    ordered_query1353 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 20 11 13 140 2 2 23 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1226 ordered_query0750 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0079
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0798_0745 :
    rowColumnCheck integerGrams directData pair0798 745 = true :=
  row_decoded_column integerGrams directData pair0798 pair0745 745 pair_query0745.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0798 pair0745 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0798 pair0745 13 18 12 19 0 0 0 0 0 pair_query0798.permutations pair_query0745.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0798 pair0745 798 745 194 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0798 pair_query0745 holo_map194 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    12 19 18 8 1 13 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0883 ordered_query1291 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0554 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 19 12 18 202 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0890 ordered_query0822 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 12 19 13 202 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1218 ordered_query1286 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 19 12 13 8 1 24 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1225 ordered_query0817 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0963 (by decide +kernel) )) scalar065_10)

theorem coefficient_0798_0798 :
    rowColumnCheck integerGrams directData pair0798 798 = true :=
  row_decoded_column integerGrams directData pair0798 pair0798 798 pair_query0798.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0798 pair0798 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0798
    pair0798 13 18 13 18 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0798.permutations pair_query0798.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0798 pair0798 798 798 194 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0798 pair_query0798 holo_map194
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 18 18 0 0 13 18 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0884 ordered_query1224 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0889 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 18
    13 18 194 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0889 ordered_query0889 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 13 18 13 194 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1219
    ordered_query1219 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 18 13 13 0 0 18 13 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1224 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1219 (by decide +kernel) )) scalar056_13)

theorem coefficient_0798_0850 :
    rowColumnCheck integerGrams directData pair0798 850 = true :=
  row_decoded_column integerGrams directData pair0798 pair0850 850 pair_query0850.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0798 pair0850 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0798
    pair0850 13 18 14 17 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0798.permutations pair_query0850.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0798 pair0850 798 850 194 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0798 pair_query0850
    holo_map194 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 14 17 18 128 1 33 34 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0885 ordered_query1157 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    17 14 18 66 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0888 ordered_query0956 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 14 17 13 66 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1220
    ordered_query1152 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 17 14 13 128 1 24 23 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1223 ordered_query0951 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0983
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0798_0901 :
    rowColumnCheck integerGrams directData pair0798 901 = true :=
  row_decoded_column integerGrams directData pair0798 pair0901 901 pair_query0901.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0798 pair0901 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0798 pair0901 13 18 15 16 0 0 0 0 0 pair_query0798.permutations pair_query0901.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0798 pair0901 798 901 194 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0798 pair_query0901 holo_map194 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    15 16 18 136 1 23 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0886 ordered_query1090 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0924 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 16 15 18 74 3 2 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0887 ordered_query1023 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 15 16 13 74 3 9 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1221 ordered_query1085 mixed_map074 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 16 15 13 136 1 14 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1222 ordered_query1018
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0593 (by decide +kernel) )) scalar065_10)

theorem coefficient_0798_1427 :
    rowColumnCheck integerGrams directData pair0798 1427 = true :=
  row_decoded_column integerGrams directData pair0798 pair1427 1427 pair_query1427.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0798 pair1427 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0798 pair1427 13 18 26 36 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0798.permutations
    pair_query1427.permutations (row_hnum_of_cached_queries integerGrams directData pair0798 pair1427 798 1427 194 3 4 7 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0798
    pair_query1427 holo_map194 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 26 36 18 234 3 3 17 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0897 ordered_query2430 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 36 26 18 40 2 4 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0907 ordered_query1760
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 26 36 13 40 2 26 13 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1232 ordered_query2425 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0741 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 36 26 13 234 3 14 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
    ordered_query1242 ordered_query1755 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) )) scalar056_01)

theorem coefficient_0798_1541 :
    rowColumnCheck integerGrams directData pair0798 1541 = true :=
  row_decoded_column integerGrams directData pair0798 pair1541 1541 pair_query1541.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0798 pair1541 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0798
    pair1541 13 18 29 33 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0798.permutations pair_query1541.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0798 pair1541 798 1541 194 3 4 8 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0798 pair_query1541 holo_map194
    holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 29 33 18 42 2 4 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0900 ordered_query2229 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 33 29 18 232 3 3 15 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0904 ordered_query1961 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 29 33 13 232 3 16 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1235 ordered_query2224
    mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 33 29 13 42 2 22 13 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1239 ordered_query1956 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629 (by decide +kernel) )) scalar056_06)

theorem coefficient_0799_0153 :
    rowColumnCheck integerGrams directData pair0799 153 = true :=
  row_decoded_column integerGrams directData pair0799 pair0153 153 pair_query0153.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0799 pair0153 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0799 pair0153 13 19 2 22 0 0 0 0 0 pair_query0799.permutations pair_query0153.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0799 pair0153 799 153 202 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0799 pair_query0153 holo_map202 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 2
    22 19 192 2 19 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0873 ordered_query1493 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 22 2 19 10 2 4 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0893 ordered_query0153 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 2 22 13 10 2 19 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1275 ordered_query1487 mixed_map010 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 22 2 13 192 2 2 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1295 ordered_query0147 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0064 (by decide +kernel) )) scalar065_10)

theorem coefficient_0799_0402 :
    rowColumnCheck integerGrams directData pair0799 402 = true :=
  row_decoded_column integerGrams directData pair0799 pair0402 402 pair_query0402.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0799 pair0402 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0799 pair0402 13 19 6 21 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0799.permutations
    pair_query0402.permutations (row_hnum_of_cached_queries integerGrams directData pair0799 pair0402 799 402 202 3 3 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0799
    pair_query0402 holo_map202 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 6 21 19 196 2 27 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0877 ordered_query1426 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    21 6 19 14 3 6 3 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0892 ordered_query0421 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 6 21 13 14 3 10 12 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1279
    ordered_query1420 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 21 6 13 196 2 2 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1294 ordered_query0415 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0078
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0799_0635 :
    rowColumnCheck integerGrams directData pair0799 635 = true :=
  row_decoded_column integerGrams directData pair0799 pair0635 635 pair_query0635.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0799 pair0635 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0799
    pair0635 13 19 10 20 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0799.permutations pair_query0635.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0799 pair0635 799 635 202 3 3 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0799 pair_query0635
    holo_map202 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 10 20 19 132 2 27 11 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0881 ordered_query1359 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    20 10 19 78 3 6 3 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0891 ordered_query0689 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 10 20 13 78 3 10 12 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1283
    ordered_query1353 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 20 10 13 132 2 2 22 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1293 ordered_query0683 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0078
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0799_0744 :
    rowColumnCheck integerGrams directData pair0799 744 = true :=
  row_decoded_column integerGrams directData pair0799 pair0744 744 pair_query0744.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0799 pair0744 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0799 pair0744 13 19 12 18 0 0 0 0 0 pair_query0799.permutations pair_query0744.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0799 pair0744 799 744 202 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0799 pair_query0744 holo_map202 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    12 18 19 8 1 13 24 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0883 ordered_query1225 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0544 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 18 12 19 194 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0889 ordered_query0823 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 12 18 13 194 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1285 ordered_query1219 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 18 12 13 8 1 34 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1291 ordered_query0817 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1363 (by decide +kernel) )) scalar065_10)

theorem coefficient_0799_0799 :
    rowColumnCheck integerGrams directData pair0799 799 = true :=
  row_decoded_column integerGrams directData pair0799 pair0799 799 pair_query0799.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0799 pair0799 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0799
    pair0799 13 19 13 19 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0799.permutations pair_query0799.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0799 pair0799 799 799 202 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0799 pair_query0799 holo_map202
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 19 19 0 0 13 19 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0884 ordered_query1292 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0890 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 19
    13 19 202 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0890 ordered_query0890 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 13 19 13 202 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1286
    ordered_query1286 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 19 13 13 0 0 19 13 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1292 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1286 (by decide +kernel) )) scalar056_13)

theorem coefficient_0799_0849 :
    rowColumnCheck integerGrams directData pair0799 849 = true :=
  row_decoded_column integerGrams directData pair0799 pair0849 849 pair_query0849.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0799 pair0849 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0799 pair0849 13 19 14 16 0 0 0 0 0 pair_query0799.permutations pair_query0849.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0799 pair0849 799 849 202 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0799 pair_query0849 holo_map202 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    14 16 19 128 1 33 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0885 ordered_query1091 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1324 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 16 14 19 74 3 2 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0887 ordered_query0957 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 14 16 13 74 3 10 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1287 ordered_query1085 mixed_map074 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 16 14 13 128 1 14 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1289 ordered_query0951
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0583 (by decide +kernel) )) scalar065_10)

theorem coefficient_0799_0902 :
    rowColumnCheck integerGrams directData pair0799 902 = true :=
  row_decoded_column integerGrams directData pair0799 pair0902 902 pair_query0902.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0799 pair0902 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0799
    pair0902 13 19 15 17 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0799.permutations pair_query0902.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0799 pair0902 799 902 202 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0799 pair_query0902
    holo_map202 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 15 17 19 136 1 23 24 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0886 ordered_query1158 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0944 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    17 15 19 66 2 2 4 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0888 ordered_query1024 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 15 17 13 66 2 13 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1288
    ordered_query1152 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0375 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 17 15 13 136 1 34 33 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1290 ordered_query1018 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1393
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0799_1386 :
    rowColumnCheck integerGrams directData pair0799 1386 = true :=
  row_decoded_column integerGrams directData pair0799 pair1386 1386 pair_query1386.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0799 pair1386 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0799
    pair1386 13 19 25 36 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0799.permutations pair_query1386.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0799 pair1386 799 1386 202 3 3 7 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0799 pair_query1386 holo_map202
    holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 25 36 19 226 3 4 17 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0896 ordered_query2431 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 36 25 19 40 2 4 22 28 1
    (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0907 ordered_query1694 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 25 36 13 40 2 27 13 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1298
    ordered_query2425 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 36 25 13 226 3 14 9
    18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1309 ordered_query1688 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0261
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0799_1540 :
    rowColumnCheck integerGrams directData pair0799 1540 = true :=
  row_decoded_column integerGrams directData pair0799 pair1540 1540 pair_query1540.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0799 pair1540 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0799 pair1540 13 19 29 32 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0799.permutations
    pair_query1540.permutations (row_hnum_of_cached_queries integerGrams directData pair0799 pair1540 799 1540 202 3 3 8 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0799
    pair_query1540 holo_map202 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 29 32 19 42 2 4 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0900 ordered_query2163 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    32 29 19 224 3 4 15 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0903 ordered_query1962 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 29 32 13 224 3 16 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1302 ordered_query2157 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    32 29 13 42 2 23 13 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1305 ordered_query1956 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0657 (by decide +kernel) )) scalar056_02)

theorem coefficient_0800_0087 :
    rowColumnCheck integerGrams directData pair0800 87 = true :=
  row_decoded_column integerGrams directData pair0800 pair0087 87 pair_query0087.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0800 pair0087 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0800 pair0087 13 20 1 21 0 0 0 0 0 pair_query0800.permutations pair_query0087.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0800 pair0087 800 87 78 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0800 pair_query0087 holo_map078 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 1
    21 20 64 1 11 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0872 ordered_query1427 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0464 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 21 1 20 14 3 6 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0892 ordered_query0087 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 1 21 13 14 3 11 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1341 ordered_query1420 mixed_map014 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 21 1 13 64 1 34 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1361 ordered_query0080 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1361 (by decide +kernel) )) scalar065_10)

theorem coefficient_0800_0342 :
    rowColumnCheck integerGrams directData pair0800 342 = true :=
  row_decoded_column integerGrams directData pair0800 pair0342 342 pair_query0342.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0800 pair0342 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0800
    pair0342 13 20 5 22 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0800.permutations pair_query0342.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0800 pair0342 800 342 78 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0800 pair_query0342
    holo_map078 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 5 22 20 68 1 31 34 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0876 ordered_query1494 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    22 5 20 10 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0893 ordered_query0355 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 5 22 13 10 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1345
    ordered_query1487 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 22 5 13 68 1 24 21 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1362 ordered_query0348 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0981
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0800_0517 :
    rowColumnCheck integerGrams directData pair0800 517 = true :=
  row_decoded_column integerGrams directData pair0800 pair0517 517 pair_query0517.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0800 pair0517 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0800 pair0517 13 20 8 17 0 0 0 0 0 pair_query0800.permutations pair_query0517.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0800 pair0517 800 517 78 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0800 pair_query0517 holo_map078 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 8
    17 20 12 2 25 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0879 ordered_query1159 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0702 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 17 8 20 66 2 2 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0888 ordered_query0556 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0064
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 8 17 13 66 2 19 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1348 ordered_query1152 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 17 8 13 12 2 11 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1357 ordered_query0549 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0328 (by decide +kernel) )) scalar065_10)

theorem coefficient_0800_0574 :
    rowColumnCheck integerGrams directData pair0800 574 = true :=
  row_decoded_column integerGrams directData pair0800 pair0574 574 pair_query0574.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0800 pair0574 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0800 pair0574 13 20 9 16 0 0 0 0 0 pair_query0800.permutations pair_query0574.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0800 pair0574 800 574 78 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0800 pair_query0574 holo_map078 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9
    16 20 4 1 31 4 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0880 ordered_query1092 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1244 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 16 9 20 74 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0887 ordered_query0623 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0041
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 9 16 13 74 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1349 ordered_query1085 mixed_map074 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 16 9 13 4 1 14 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1356 ordered_query0616 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0581 (by decide +kernel) )) scalar065_10)

theorem coefficient_0800_0634 :
    rowColumnCheck integerGrams directData pair0800 634 = true :=
  row_decoded_column integerGrams directData pair0800 pair0634 634 pair_query0634.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0800 pair0634 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0800
    pair0634 13 20 10 19 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0800.permutations pair_query0634.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0800 pair0634 800 634 78 3 6 3 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0800 pair_query0634 holo_map078
    holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 10 19 20 132 2 27 2 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0881 ordered_query1293 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0758 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 19 10 20 202 3 3 5 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0890 ordered_query0690 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0059
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 10 19 13 202 3 13 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1350 ordered_query1286
    mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 19 10 13 132 2 11 22 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1359 ordered_query0683 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0330
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0800_0689 :
    rowColumnCheck integerGrams directData pair0800 689 = true :=
  row_decoded_column integerGrams directData pair0800 pair0689 689 pair_query0689.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0800 pair0689 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0800 pair0689 13 20 11 18 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0800.permutations
    pair_query0689.permutations (row_hnum_of_cached_queries integerGrams directData pair0800 pair0689 800 689 78 3 6 4 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0800
    pair_query0689 holo_map078 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 11 18 20 140 2 26 2 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0882 ordered_query1226 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0730 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    18 11 20 194 3 4 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0889 ordered_query0757 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 11 18 13 194 3 13 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1351 ordered_query1219 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    18 11 13 140 2 11 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1358 ordered_query0750 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0331 (by decide +kernel) )) scalar056_02)

theorem coefficient_0800_0800 :
    rowColumnCheck integerGrams directData pair0800 800 = true :=
  row_decoded_column integerGrams directData pair0800 pair0800 800 pair_query0800.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0800 pair0800 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0800
    pair0800 13 20 13 20 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0800.permutations pair_query0800.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0800 pair0800 800 800 78 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0800 pair_query0800 holo_map078
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 20 20 0 0 13 20 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0884 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0891 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 20
    13 20 78 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0891 ordered_query0891 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 13 20 13 78 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1353
    ordered_query1353 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 13 13 0 0 20 13 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1360 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1353 (by decide +kernel) )) scalar056_13)

theorem coefficient_0800_1343 :
    rowColumnCheck integerGrams directData pair0800 1343 = true :=
  row_decoded_column integerGrams directData pair0800 pair1343 1343 pair_query1343.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0800 pair1343 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0800
    pair1343 13 20 24 35 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0800.permutations pair_query1343.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0800 pair1343 800 1343 78 3 6 7 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0800 pair_query1343 holo_map078
    holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 24 35 20 98 2 2 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0895 ordered_query2365 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 35 24 20 44 3 6 14 18 1
    (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0906 ordered_query1628 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0122
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 24 35 13 44 3 17 12 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1364 ordered_query2358
    mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 35 24 13 98 2 23 11 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1375 ordered_query1621 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0655 (by decide +kernel) )) scalar056_06)

theorem coefficient_0800_1501 :
    rowColumnCheck integerGrams directData pair0800 1501 = true :=
  row_decoded_column integerGrams directData pair0800 pair1501 1501 pair_query1501.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0800 pair1501 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0800 pair1501 13 20 28 31 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0800.permutations
    pair_query1501.permutations (row_hnum_of_cached_queries integerGrams directData pair0800 pair1501 800 1501 78 3 6 8 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0800
    pair_query1501 holo_map078 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 28 31 20 46 3 6 16 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0899 ordered_query2097 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    31 28 20 96 2 2 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0902 ordered_query1896 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 28 31 13 96 2 27 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1368 ordered_query2090 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 20 31 28 13 46 3 15 12 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1371 ordered_query1889 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) )) scalar056_01)

theorem coefficient_0801_0086 :
    rowColumnCheck integerGrams directData pair0801 86 = true :=
  row_decoded_column integerGrams directData pair0801 pair0086 86 pair_query0086.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0801 pair0086 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0801 pair0086 13 21 1 20 0 0 0 0 0 pair_query0801.permutations pair_query0086.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0801 pair0086 801 86 14 3 6 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0801 pair_query0086 holo_map014 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 1 20
    21 64 1 11 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0872 ordered_query1361 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0474 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 20 1 21 78 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0891 ordered_query0088 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 1 20 13 78 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1408 ordered_query1353 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 20 1 13 64 1 24 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1427 ordered_query0080 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0961 (by decide +kernel) )) scalar065_10)

theorem coefficient_0801_0275 :
    rowColumnCheck integerGrams directData pair0801 275 = true :=
  row_decoded_column integerGrams directData pair0801 pair0275 275 pair_query0275.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0801 pair0275 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0801 pair0275 13 21 4 17 0 0 0 0 0 pair_query0801.permutations pair_query0275.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0801 pair0275 801 275 14 3 6 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0801 pair_query0275 holo_map014 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 4 17
    21 76 2 25 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0875 ordered_query1160 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0702 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 17 4 21 66 2 2 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0888 ordered_query0289 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0065
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 4 17 13 66 2 18 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1411 ordered_query1152 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 17 4 13 76 2 11 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1424 ordered_query0281 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0328 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
