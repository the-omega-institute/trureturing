/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First009/Proofs/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First009/Proofs/ColumnBatches/Batch002.coefficient_0573_0514
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0573_0514 :
    rowColumnCheck integerGrams directData pair0573 514 = true :=
  row_decoded_column integerGrams directData pair0573 pair0514 514 pair_query0514.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0573 pair0514 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0573 pair0514 9 15 8 14 0 0 0 0 0 pair_query0573.permutations pair_query0514.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0573 pair0514 573 514 140 2 12 10 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0573 pair_query0514 holo_map140 holo_dim2 holo_nums2 entry_holo2_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    8 14 15 8 1 12 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0611 ordered_query0953 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0503 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 14 8 15 132 2 23 20 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0617 ordered_query0551 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0664 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 8 14 9 132 2 25 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1013 ordered_query0947 mixed_map132 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0726 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 14 8 9 8 1 33 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1019 ordered_query0545 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1322 (by decide +kernel) )) scalar065_10)

theorem coefficient_0573_0573 :
    rowColumnCheck integerGrams directData pair0573 573 = true :=
  row_decoded_column integerGrams directData pair0573 pair0573 573 pair_query0573.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0573 pair0573 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0573
    pair0573 9 15 9 15 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query0573.permutations pair_query0573.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0573 pair0573 573 573 140 2 12 12 14 (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query0573 pair_query0573 holo_map140
    holo_dim2 holo_nums2 entry_holo2_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 15 15 0 0 9 15 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query0612 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0618 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 15 9
    15 140 2 22 22 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query0618 ordered_query0618 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0638 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 9 15 9 140 2 27 27 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query1014
    ordered_query1014 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0783 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 9 9 0 0 15 9 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query1020 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1014 (by decide +kernel) )) scalar056_15)

theorem coefficient_0573_0627 :
    rowColumnCheck integerGrams directData pair0573 627 = true :=
  row_decoded_column integerGrams directData pair0573 pair0627 627 pair_query0627.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0573 pair0627 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0573 pair0627 9 15 10 12 0 0 0 0 0 pair_query0573.permutations pair_query0627.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0573 pair0627 573 627 140 2 12 11 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0573 pair_query0627 holo_map140 holo_dim2 holo_nums2 entry_holo2_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    10 12 15 128 1 32 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0613 ordered_query0819 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1283 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 12 10 15 12 2 21 22 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0615 ordered_query0685 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0610 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 10 12 9 12 2 27 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1015 ordered_query0813 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0780 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12 10 9 128 1 13 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1017 ordered_query0679
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0542 (by decide +kernel) )) scalar065_10)

theorem coefficient_0573_0684 :
    rowColumnCheck integerGrams directData pair0573 684 = true :=
  row_decoded_column integerGrams directData pair0573 pair0684 684 pair_query0684.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0573 pair0684 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0573 pair0684 9 15 11 13 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query0573.permutations
    pair_query0684.permutations (row_hnum_of_cached_queries integerGrams directData pair0573 pair0684 573 684 140 2 12 13 14 (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2
    pair_query0573 pair_query0684 holo_map140 holo_dim2 holo_nums2 entry_holo2_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 11 13 15 136 1 22 23 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0614 ordered_query0886 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0903 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 13 11 15 4 1 21 23 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0616 ordered_query0752 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0863 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 11 13 9 4 1 33 31 40 1 1 (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1016 ordered_query0880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1351 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 13 11 9 136 1 33 32 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1018 ordered_query0746 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1352 (by decide +kernel) )) scalar056_11)

theorem coefficient_0573_1055 :
    rowColumnCheck integerGrams directData pair0573 1055 = true :=
  row_decoded_column integerGrams directData pair0573 pair1055 1055 pair_query1055.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0573 pair1055 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0573
    pair1055 9 15 18 20 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0573.permutations pair_query1055.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0573 pair1055 573 1055 140 2 12 2 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0573 pair_query1055 holo_map140
    holo_dim2 holo_nums2 entry_holo2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 18 20 15 198 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0621 ordered_query1355 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 20 18 15 74 3 5 9 18 (-1)
    1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0623 ordered_query1221 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 18 20 9 74 3 4 13 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1023 ordered_query1349
    mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 20 18 9 198 3 6 9 18 (-1) (-1) 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1025 ordered_query1215 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) )) scalar063_01)

theorem coefficient_0573_1377 :
    rowColumnCheck integerGrams directData pair0573 1377 = true :=
  row_decoded_column integerGrams directData pair0573 pair1377 1377 pair_query1377.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0573 pair1377 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0573
    pair1377 9 15 25 27 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0573.permutations pair_query1377.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0573 pair1377 573 1377 140 2 12 3 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0573 pair_query1377 holo_map140
    holo_dim2 holo_nums2 entry_holo2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 25 27 15 230 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0628 ordered_query1824 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 27 25 15 106 3 5 9 18 (-1)
    1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0630 ordered_query1690 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 25 27 9 106 3 4 13 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1030 ordered_query1818
    mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 27 25 9 230 3 6 9 18 (-1) (-1) 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1032 ordered_query1684 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) )) scalar063_01)

theorem coefficient_0573_1650 :
    rowColumnCheck integerGrams directData pair0573 1650 = true :=
  row_decoded_column integerGrams directData pair0573 pair1650 1650 pair_query1650.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0573 pair1650 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0573
    pair1650 9 15 32 34 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0573.permutations pair_query1650.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0573 pair1650 573 1650 140 2 12 4 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0573 pair_query1650 holo_map140
    holo_dim2 holo_nums2 entry_holo2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 32 34 15 228 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0635 ordered_query2293 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 34 32 15 104 3 5 9 18 (-1)
    1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0637 ordered_query2159 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 32 34 9 104 3 4 13 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1037 ordered_query2287
    mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 34 32 9 228 3 6 9 18 (-1) (-1) 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1039 ordered_query2153 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) )) scalar063_01)

theorem coefficient_0573_1874 :
    rowColumnCheck integerGrams directData pair0573 1874 = true :=
  row_decoded_column integerGrams directData pair0573 pair1874 1874 pair_query1874.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0573 pair1874 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0573
    pair1874 9 15 39 41 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0573.permutations pair_query1874.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0573 pair1874 573 1874 140 2 12 5 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0573 pair_query1874 holo_map140
    holo_dim2 holo_nums2 entry_holo2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 39 41 15 197 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0642 ordered_query2762 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 41 39 15 73 3 5 9 18 (-1)
    1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0644 ordered_query2628 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 39 41 9 73 3 4 13 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1044 ordered_query2756
    mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 41 39 9 197 3 6 9 18 (-1) (-1) 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1046 ordered_query2622 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) )) scalar063_01)

theorem coefficient_0573_2109 :
    rowColumnCheck integerGrams directData pair0573 2109 = true :=
  row_decoded_column integerGrams directData pair0573 pair2109 2109 pair_query2109.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0573 pair2109 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0573
    pair2109 9 15 49 51 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0573.permutations pair_query2109.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0573 pair2109 573 2109 140 2 12 6 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0573 pair_query2109 holo_map140
    holo_dim2 holo_nums2 entry_holo2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 49 51 15 213 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0652 ordered_query3432 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 51 49 15 89 3 5 9 18 (-1)
    1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0654 ordered_query3298 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 49 51 9 89 3 4 13 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1054 ordered_query3426
    mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 51 49 9 213 3 6 9 18 (-1) (-1) 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1056 ordered_query3292 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) )) scalar063_01)

theorem coefficient_0573_2244 :
    rowColumnCheck integerGrams directData pair0573 2244 = true :=
  row_decoded_column integerGrams directData pair0573 pair2244 2244 pair_query2244.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0573 pair2244 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0573
    pair2244 9 15 59 61 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0573.permutations pair_query2244.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0573 pair2244 573 2244 140 2 12 7 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0573 pair_query2244 holo_map140
    holo_dim2 holo_nums2 entry_holo2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 59 61 15 212 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0662 ordered_query4102 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 61 59 15 88 3 5 9 18 (-1)
    1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0664 ordered_query3968 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 59 61 9 88 3 4 13 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1064 ordered_query4096
    mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 61 59 9 212 3 6 9 18 (-1) (-1) 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1066 ordered_query3962 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) )) scalar063_01)

theorem coefficient_0574_0087 :
    rowColumnCheck integerGrams directData pair0574 87 = true :=
  row_decoded_column integerGrams directData pair0574 pair0087 87 pair_query0087.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0574 pair0087 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0574
    pair0087 9 16 1 21 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0574.permutations pair_query0087.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0574 pair0087 574 87 78 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0574 pair_query0087 holo_map078
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 1 21 16 68 1 11 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0604 ordered_query1423 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0454 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 21 1 16 10 2 3 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0624 ordered_query0083 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0085 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 16 1 21 9 10 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1073 ordered_query1416 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 21 1 9 68 1 4 1 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1093 ordered_query0076 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0161 (by decide +kernel) )) scalar036_02)

theorem coefficient_0574_0342 :
    rowColumnCheck integerGrams directData pair0574 342 = true :=
  row_decoded_column integerGrams directData pair0574 pair0342 342 pair_query0342.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0574 pair0342 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0574 pair0342 9 16 5 22 0 0 0 0 0 pair_query0574.permutations pair_query0342.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0574 pair0342 574 342 78 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0574 pair_query0342 holo_map078 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 5
    22 16 64 1 21 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0608 ordered_query1490 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0854 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 22 5 16 14 3 5 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0625 ordered_query0351 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 5 22 9 14 3 7 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1077 ordered_query1483 mixed_map014 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 22 5 9 64 1 4 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1094 ordered_query0344 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0191 (by decide +kernel) )) scalar065_10)

theorem coefficient_0574_0517 :
    rowColumnCheck integerGrams directData pair0574 517 = true :=
  row_decoded_column integerGrams directData pair0574 pair0517 517 pair_query0517.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0574 pair0517 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0574
    pair0517 9 16 8 17 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0574.permutations pair_query0517.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0574 pair0517 574 517 78 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0574 pair_query0517 holo_map078
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 8 17 16 8 1 12 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0611 ordered_query1155 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 17 8 16 70 2 2 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0620 ordered_query0552 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0057 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 16 8 17 9 70 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1080 ordered_query1148 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 17 8 9 8 1 4 2 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1089 ordered_query0545 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0162 (by decide +kernel) )) scalar036_02)

theorem coefficient_0574_0574 :
    rowColumnCheck integerGrams directData pair0574 574 = true :=
  row_decoded_column integerGrams directData pair0574 pair0574 574 pair_query0574.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0574 pair0574 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0574 pair0574 9 16 9 16 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0574.permutations
    pair_query0574.permutations (row_hnum_of_cached_queries integerGrams directData pair0574 pair0574 574 574 78 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0574
    pair_query0574 holo_map078 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 16 16 0 0 9 16 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0612 ordered_query1088 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0619 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 16 9 16 78 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0619 ordered_query0619 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 9 16 9 78 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query1081 ordered_query1081 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    16 9 9 0 0 16 9 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1088 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1081 (by decide +kernel) )) scalar036_03)

theorem coefficient_0574_0634 :
    rowColumnCheck integerGrams directData pair0574 634 = true :=
  row_decoded_column integerGrams directData pair0574 pair0634 634 pair_query0634.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0574 pair0634 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0574 pair0634 9 16 10 19 0 0 0 0 0 pair_query0574.permutations pair_query0634.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0574 pair0634 574 634 78 3 2 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0574 pair_query0634 holo_map078 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 10 19
    16 128 1 32 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0613 ordered_query1289 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1294 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 19 10 16 206 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0622 ordered_query0686 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 10 19 9 206 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1082 ordered_query1282 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 19 10 9 128 1 4 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1091 ordered_query0679 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0182 (by decide +kernel) )) scalar065_10)

theorem coefficient_0574_0689 :
    rowColumnCheck integerGrams directData pair0574 689 = true :=
  row_decoded_column integerGrams directData pair0574 pair0689 689 pair_query0689.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0574 pair0689 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0574 pair0689 9 16 11 18 0 0 0 0 0 pair_query0574.permutations pair_query0689.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0574 pair0689 574 689 78 3 2 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0574 pair_query0689 holo_map078 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 11 18
    16 136 1 22 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0614 ordered_query1222 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0894 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 18 11 16 198 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0621 ordered_query0753 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 11 18 9 198 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1083 ordered_query1215 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 18 11 9 136 1 4 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1090 ordered_query0746 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0192 (by decide +kernel) )) scalar065_10)

theorem coefficient_0574_0800 :
    rowColumnCheck integerGrams directData pair0574 800 = true :=
  row_decoded_column integerGrams directData pair0574 pair0800 800 pair_query0800.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0574 pair0800 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0574 pair0800 9 16 13 20 0 0 0 0 0 pair_query0574.permutations pair_query0800.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0574 pair0800 574 800 78 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0574 pair_query0800 holo_map078 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 13
    20 16 4 1 21 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0616 ordered_query1356 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0854 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 20 13 16 74 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0623 ordered_query0887 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0092
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 13 20 9 74 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1085 ordered_query1349 mixed_map074 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 20 13 9 4 1 4 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1092 ordered_query0880 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0191 (by decide +kernel) )) scalar065_10)

theorem coefficient_0574_1343 :
    rowColumnCheck integerGrams directData pair0574 1343 = true :=
  row_decoded_column integerGrams directData pair0574 pair1343 1343 pair_query1343.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0574 pair1343 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0574 pair1343 9 16 24 35 0 0 0 0 0 pair_query0574.permutations pair_query1343.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0574 pair1343 574 1343 78 3 2 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0574 pair_query1343 holo_map078 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 24 35
    16 102 2 2 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0627 ordered_query2361 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0081 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 35 24 16 40 2 3 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0638 ordered_query1624 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 24 35 9 40 2 24 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1096 ordered_query2354
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 35 24 9 102 2 20 11 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query1107 ordered_query1617 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) )) scalar065_10)

theorem coefficient_0574_1501 :
    rowColumnCheck integerGrams directData pair0574 1501 = true :=
  row_decoded_column integerGrams directData pair0574 pair1501 1501 pair_query1501.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0574 pair1501 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0574 pair1501 9 16 28 31 0 0 0 0 0 pair_query0574.permutations pair_query1501.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0574 pair1501 574 1501 78 3 2 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0574 pair_query1501 holo_map078 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 28 31
    16 42 2 3 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0631 ordered_query2093 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 31 28 16 100 2 2 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0634 ordered_query1892 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 28 31 9 100 2 24 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1100 ordered_query2086 First066Data.first066_mixed_map100
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 31 28 9 42 2 20 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2
    ordered_query1103 ordered_query1885 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) )) scalar065_10)

theorem coefficient_0575_0021 :
    rowColumnCheck integerGrams directData pair0575 21 = true :=
  row_decoded_column integerGrams directData pair0575 pair0021 21 pair_query0021.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0575 pair0021 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0575 pair0021 9 17 0 21 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0575.permutations
    pair_query0021.permutations (row_hnum_of_cached_queries integerGrams directData pair0575 pair0021 575 21 70 2 2 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0575
    pair_query0021 holo_map070 holo_dim2 holo_nums2 entry_holo2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 0 21 17 76 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0603 ordered_query1424 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    21 0 17 10 2 3 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0624 ordered_query0017 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 0 21 9 10 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query1139
    ordered_query1416 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 21 0 9 76 2 2 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1160 ordered_query0009 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0056
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0575_0280 :
    rowColumnCheck integerGrams directData pair0575 280 = true :=
  row_decoded_column integerGrams directData pair0575 pair0280 280 pair_query0280.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0575 pair0280 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0575 pair0280 9 17 4 22 0 0 0 0 0 pair_query0575.permutations pair_query0280.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0575 pair0280 575 280 70 2 2 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0575 pair_query0280 holo_map070 holo_dim2 holo_nums2 entry_holo2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 4
    22 17 72 2 21 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0607 ordered_query1491 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 22 4 17 14 3 5 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0625 ordered_query0285 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 4 22 9 14 3 8 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1143 ordered_query1483 mixed_map014 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 22 4 9 72 2 2 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1161 ordered_query0277 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0575_0516 :
    rowColumnCheck integerGrams directData pair0575 516 = true :=
  row_decoded_column integerGrams directData pair0575 pair0516 516 pair_query0516.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0575 pair0516 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0575 pair0516 9 17 8 16 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0575.permutations
    pair_query0516.permutations (row_hnum_of_cached_queries integerGrams directData pair0575 pair0516 575 516 70 2 2 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0575
    pair_query0516 holo_map070 holo_dim2 holo_nums2 entry_holo2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 8 16 17 8 1 12 4 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0611 ordered_query1089 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0484 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    16 8 17 78 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0619 ordered_query0553 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 8 16 9 78 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1147
    ordered_query1081 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 16 8 9 8 1 14 2 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1155 ordered_query0545 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0562
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0575_0575 :
    rowColumnCheck integerGrams directData pair0575 575 = true :=
  row_decoded_column integerGrams directData pair0575 pair0575 575 pair_query0575.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0575 pair0575 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0575
    pair0575 9 17 9 17 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0575.permutations pair_query0575.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0575 pair0575 575 575 70 2 2 2 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0575 pair_query0575 holo_map070 holo_dim2
    holo_nums2 entry_holo2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 17 17 0 0 9 17 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0612
    ordered_query1156 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0620 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 17 9 17 70 2 2 2 28 1
    1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0620 ordered_query0620 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0058
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 9 17 9 70 2 11 11 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1148 ordered_query1148 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 17 9 9 0 0 17 9 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1156 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1148 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0575_0633 :
    rowColumnCheck integerGrams directData pair0575 633 = true :=
  row_decoded_column integerGrams directData pair0575 pair0633 633 pair_query0633.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0575 pair0633 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0575 pair0633 9 17 10 18 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0575.permutations
    pair_query0633.permutations (row_hnum_of_cached_queries integerGrams directData pair0575 pair0633 575 633 70 2 2 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0575
    pair_query0633 holo_map070 holo_dim2 holo_nums2 entry_holo2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 10 18 17 128 1 32 24 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0613 ordered_query1223 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1304 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 18 10 17 198 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0621 ordered_query0687 mixed_map198
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 10 18 9 198 3 10 9 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1149 ordered_query1215 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 18 10 9 128 1 34 22 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1157 ordered_query0679 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1382 (by decide +kernel) )) scalar063_00)

theorem coefficient_0575_0690 :
    rowColumnCheck integerGrams directData pair0575 690 = true :=
  row_decoded_column integerGrams directData pair0575 pair0690 690 pair_query0690.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0575 pair0690 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0575 pair0690 9 17 11 19 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0575.permutations
    pair_query0690.permutations (row_hnum_of_cached_queries integerGrams directData pair0575 pair0690 575 690 70 2 2 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0575
    pair_query0690 holo_map070 holo_dim2 holo_nums2 entry_holo2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 11 19 17 136 1 22 34 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0614 ordered_query1290 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0914 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 19 11 17 206 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0622 ordered_query0754 mixed_map206
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 11 19 9 206 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1150 ordered_query1282 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 19 11 9 136 1 24 32 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1158 ordered_query0746 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0992 (by decide +kernel) )) scalar063_00)

theorem coefficient_0575_0746 :
    rowColumnCheck integerGrams directData pair0575 746 = true :=
  row_decoded_column integerGrams directData pair0575 pair0746 746 pair_query0746.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0575 pair0746 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0575 pair0746 9 17 12 20 0 0 0 0 0 pair_query0575.permutations pair_query0746.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0575 pair0746 575 746 70 2 2 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0575 pair_query0746 holo_map070 holo_dim2 holo_nums2 entry_holo2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 12
    20 17 12 2 21 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0615 ordered_query1357 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 20 12 17 74 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0623 ordered_query0821 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 12 20 9 74 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1151 ordered_query1349 mixed_map074 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 20 12 9 12 2 2 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1159 ordered_query0813 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0575_1300 :
    rowColumnCheck integerGrams directData pair0575 1300 = true :=
  row_decoded_column integerGrams directData pair0575 pair1300 1300 pair_query1300.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0575 pair1300 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0575 pair1300 9 17 23 35 0 0 0 0 0 pair_query0575.permutations pair_query1300.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0575 pair1300 575 1300 70 2 2 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0575 pair_query1300 holo_map070 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 23
    35 17 110 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0626 ordered_query2362 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 35 23 17 40 2 3 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0638 ordered_query1558 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 23 35 9 40 2 25 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1162 ordered_query2354
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 35 23 9 110 3 14 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1174 ordered_query1550 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_0575_1467 :
    rowColumnCheck integerGrams directData pair0575 1467 = true :=
  row_decoded_column integerGrams directData pair0575 pair1467 1467 pair_query1467.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0575 pair1467 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0575
    pair1467 9 17 27 36 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0575.permutations pair_query1467.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0575 pair1467 575 1467 70 2 2 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0575 pair_query1467 holo_map070
    holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 27 36 17 106 3 5 17 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0630 ordered_query2429 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 36 27 17 44 3 5 15 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0639 ordered_query1826 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0105
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 27 36 9 44 3 16 13 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1166 ordered_query2421
    mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 36 27 9 106 3 14 13 18 (-1) (-1)
    11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1175 ordered_query1818 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0575_1500 :
    rowColumnCheck integerGrams directData pair0575 1500 = true :=
  row_decoded_column integerGrams directData pair0575 pair1500 1500 pair_query1500.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0575 pair1500 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0575 pair1500 9 17 28 30 0 0 0 0 0 pair_query0575.permutations pair_query1500.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0575 pair1500 575 1500 70 2 2 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0575 pair_query1500 holo_map070 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 28
    30 17 42 2 3 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0631 ordered_query2027 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 30 28 17 108 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0633 ordered_query1893 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 28 30 9 108 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1167 ordered_query2019 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 30 28 9 42 2 21 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1169 ordered_query1885 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) )) scalar065_10)

theorem coefficient_0575_1542 :
    rowColumnCheck integerGrams directData pair0575 1542 = true :=
  row_decoded_column integerGrams directData pair0575 pair1542 1542 pair_query1542.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0575 pair1542 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0575 pair1542 9 17 29 34 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0575.permutations
    pair_query1542.permutations (row_hnum_of_cached_queries integerGrams directData pair0575 pair1542 575 1542 70 2 2 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0575
    pair_query1542 holo_map070 holo_dim2 holo_nums2 entry_holo2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 29 34 17 46 3 5 17 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0632 ordered_query2295 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    34 29 17 104 3 5 15 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0637 ordered_query1960 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 29 34 9 104 3 16 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1168 ordered_query2287 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    34 29 9 46 3 14 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1173 ordered_query1952 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0265 (by decide +kernel) )) scalar063_02)

theorem coefficient_0575_1955 :
    rowColumnCheck integerGrams directData pair0575 1955 = true :=
  row_decoded_column integerGrams directData pair0575 pair1955 1955 pair_query1955.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0575 pair1955 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0575 pair1955 9 17 42 44 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0575.permutations
    pair_query1955.permutations (row_hnum_of_cached_queries integerGrams directData pair0575 pair1955 575 1955 70 2 2 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0575
    pair_query1955 holo_map070 holo_dim2 holo_nums2 entry_holo2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 42 44 17 9 2 3 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0645 ordered_query2965 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    44 42 17 79 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0647 ordered_query2831 mixed_map079 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 42 44 9 79 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1181
    ordered_query2957 mixed_map079 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 44 42 9 9 2 5 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1183 ordered_query2823 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0152
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0575_2160 :
    rowColumnCheck integerGrams directData pair0575 2160 = true :=
  row_decoded_column integerGrams directData pair0575 pair2160 2160 pair_query2160.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0575 pair2160 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0575 pair2160 9 17 52 54 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0575.permutations
    pair_query2160.permutations (row_hnum_of_cached_queries integerGrams directData pair0575 pair2160 575 2160 70 2 2 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0575
    pair_query2160 holo_map070 holo_dim2 holo_nums2 entry_holo2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 52 54 17 25 2 3 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0655 ordered_query3635 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    54 52 17 95 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0657 ordered_query3501 mixed_map095 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 52 54 9 95 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1191
    ordered_query3627 mixed_map095 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 54 52 9 25 2 5 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1193 ordered_query3493 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0152
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0575_2265 :
    rowColumnCheck integerGrams directData pair0575 2265 = true :=
  row_decoded_column integerGrams directData pair0575 pair2265 2265 pair_query2265.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0575 pair2265 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0575 pair2265 9 17 62 64 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0575.permutations
    pair_query2265.permutations (row_hnum_of_cached_queries integerGrams directData pair0575 pair2265 575 2265 70 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0575
    pair_query2265 holo_map070 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 62 64 17 24 2 3 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0665 ordered_query4305 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0098 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 64 62 17 94 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0667 ordered_query4171 mixed_map094 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 62 64 9 94 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query1201 ordered_query4297 mixed_map094 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    64 62 9 24 2 5 12 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1203 ordered_query4163 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0152 (by decide +kernel) )) scalar063_05)

theorem coefficient_0576_0216 :
    rowColumnCheck integerGrams directData pair0576 216 = true :=
  row_decoded_column integerGrams directData pair0576 pair0216 216 pair_query0216.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0576 pair0216 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0576 pair0216 9 18 3 21 0 0 0 0 0 pair_query0576.permutations pair_query0216.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0576 pair0216 576 216 198 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0576 pair_query0216 holo_map198 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 3
    21 18 204 2 18 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0606 ordered_query1425 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 21 3 18 10 2 3 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0624 ordered_query0219 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 3 21 9 10 2 18 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1209 ordered_query1416 mixed_map010 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 21 3 9 204 2 2 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1227 ordered_query0210 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0065 (by decide +kernel) )) scalar065_10)

theorem coefficient_0576_0463 :
    rowColumnCheck integerGrams directData pair0576 463 = true :=
  row_decoded_column integerGrams directData pair0576 pair0463 463 pair_query0463.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0576 pair0463 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0576 pair0463 9 18 7 22 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0576.permutations
    pair_query0463.permutations (row_hnum_of_cached_queries integerGrams directData pair0576 pair0463 576 463 198 3 4 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0576
    pair_query0463 holo_map198 holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 7 22 18 200 2 22 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0610 ordered_query1492 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    22 7 18 14 3 5 4 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0625 ordered_query0487 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 7 22 9 14 3 9 13 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1213
    ordered_query1483 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 22 7 9 200 2 2 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1228 ordered_query0478 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0083
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0576_0519 :
    rowColumnCheck integerGrams directData pair0576 519 = true :=
  row_decoded_column integerGrams directData pair0576 pair0519 519 pair_query0519.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0576 pair0519 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0576 pair0519 9 18 8 19 0 0 0 0 0 pair_query0576.permutations pair_query0519.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0576 pair0519 576 519 198 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0576 pair_query0519 holo_map198 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 8
    19 18 8 1 12 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0611 ordered_query1291 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0514 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 19 8 18 206 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0622 ordered_query0554 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0055
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 8 19 9 206 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1214 ordered_query1282 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 19 8 9 8 1 24 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1225 ordered_query0545 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0962 (by decide +kernel) )) scalar065_10)

theorem coefficient_0576_0576 :
    rowColumnCheck integerGrams directData pair0576 576 = true :=
  row_decoded_column integerGrams directData pair0576 pair0576 576 pair_query0576.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0576 pair0576 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0576
    pair0576 9 18 9 18 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0576.permutations pair_query0576.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0576 pair0576 576 576 198 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0576 pair_query0576 holo_map198
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 18 18 0 0 9 18 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0612 ordered_query1224 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0621 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 18 9
    18 198 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0621 ordered_query0621 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 9 18 9 198 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1215
    ordered_query1215 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 18 9 9 0 0 18 9 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1224 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1215 (by decide +kernel) )) scalar056_13)

theorem coefficient_0576_0632 :
    rowColumnCheck integerGrams directData pair0576 632 = true :=
  row_decoded_column integerGrams directData pair0576 pair0632 632 pair_query0632.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0576 pair0632 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0576
    pair0632 9 18 10 17 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0576.permutations pair_query0632.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0576 pair0632 576 632 198 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0576 pair_query0632
    holo_map198 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 10 17 18 128 1 32 34 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0613 ordered_query1157 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    17 10 18 70 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0620 ordered_query0688 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 10 17 9 70 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1216
    ordered_query1148 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 17 10 9 128 1 24 22 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1223 ordered_query0679 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0982
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0576_0687 :
    rowColumnCheck integerGrams directData pair0576 687 = true :=
  row_decoded_column integerGrams directData pair0576 pair0687 687 pair_query0687.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0576 pair0687 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0576 pair0687 9 18 11 16 0 0 0 0 0 pair_query0576.permutations pair_query0687.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0576 pair0687 576 687 198 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0576 pair_query0687 holo_map198 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 11
    16 18 136 1 22 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0614 ordered_query1090 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0884 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 16 11 18 78 3 2 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0619 ordered_query0755 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 11 16 9 78 3 9 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1217 ordered_query1081 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 16 11 9 136 1 14 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1222 ordered_query0746
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0592 (by decide +kernel) )) scalar065_10)

theorem coefficient_0576_0905 :
    rowColumnCheck integerGrams directData pair0576 905 = true :=
  row_decoded_column integerGrams directData pair0576 pair0905 905 pair_query0905.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0576 pair0905 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0576
    pair0905 9 18 15 20 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0576.permutations pair_query0905.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0576 pair0905 576 905 198 3 4 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0576 pair_query0905
    holo_map198 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 15 20 18 140 2 22 11 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0618 ordered_query1358 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    20 15 18 74 3 5 4 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0623 ordered_query1023 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 15 20 9 74 3 9 13 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1221
    ordered_query1349 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 20 15 9 140 2 2 27 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1226 ordered_query1014 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0083
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0576_1426 :
    rowColumnCheck integerGrams directData pair0576 1426 = true :=
  row_decoded_column integerGrams directData pair0576 pair1426 1426 pair_query1426.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0576 pair1426 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0576 pair1426 9 18 26 35 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0576.permutations
    pair_query1426.permutations (row_hnum_of_cached_queries integerGrams directData pair0576 pair1426 576 1426 198 3 4 7 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0576
    pair_query1426 holo_map198 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 26 35 18 238 3 3 17 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0629 ordered_query2363 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 35 26 18 40 2 3 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0638 ordered_query1760
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 26 35 9 40 2 26 12 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1232 ordered_query2354 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0740 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 35 26 9 238 3 14 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
    ordered_query1241 ordered_query1751 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) )) scalar056_01)

theorem coefficient_0576_1503 :
    rowColumnCheck integerGrams directData pair0576 1503 = true :=
  row_decoded_column integerGrams directData pair0576 pair1503 1503 pair_query1503.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0576 pair1503 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0576
    pair1503 9 18 28 33 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0576.permutations pair_query1503.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0576 pair1503 576 1503 198 3 4 8 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0576 pair_query1503 holo_map198
    holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 28 33 18 42 2 3 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0631 ordered_query2229 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 33 28 18 236 3 3 15 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0636 ordered_query1894 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 28 33 9 236 3 16 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1234 ordered_query2220
    mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 33 28 9 42 2 22 12 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1239 ordered_query1885 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0628 (by decide +kernel) )) scalar056_06)

theorem coefficient_0577_0152 :
    rowColumnCheck integerGrams directData pair0577 152 = true :=
  row_decoded_column integerGrams directData pair0577 pair0152 152 pair_query0152.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0577 pair0152 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0577 pair0152 9 19 2 21 0 0 0 0 0 pair_query0577.permutations pair_query0152.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0577 pair0152 577 152 206 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0577 pair_query0152 holo_map206 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 2
    21 19 196 2 19 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0605 ordered_query1426 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 21 2 19 10 2 3 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0624 ordered_query0153 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 2 21 9 10 2 19 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1275 ordered_query1416 mixed_map010 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 21 2 9 196 2 2 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1294 ordered_query0143 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0064 (by decide +kernel) )) scalar065_10)

theorem coefficient_0577_0403 :
    rowColumnCheck integerGrams directData pair0577 403 = true :=
  row_decoded_column integerGrams directData pair0577 pair0403 403 pair_query0403.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0577 pair0403 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0577
    pair0403 9 19 6 22 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0577.permutations pair_query0403.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0577 pair0403 577 403 206 3 3 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0577 pair_query0403
    holo_map206 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 6 22 19 192 2 23 11 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0609 ordered_query1493 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0655 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 22 6 19 14 3 5 3 18 1 1
    23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0625 ordered_query0421 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0093
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 6 22 9 14 3 10 13 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1279 ordered_query1483 mixed_map014
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 22 6 9 192 2 2 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1295 ordered_query0411 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0082 (by decide +kernel) )) scalar056_06)

theorem coefficient_0577_0518 :
    rowColumnCheck integerGrams directData pair0577 518 = true :=
  row_decoded_column integerGrams directData pair0577 pair0518 518 pair_query0518.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0577 pair0518 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0577 pair0518 9 19 8 18 0 0 0 0 0 pair_query0577.permutations pair_query0518.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0577 pair0518 577 518 206 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0577 pair_query0518 holo_map206 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 8
    18 19 8 1 12 24 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0611 ordered_query1225 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0504 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 18 8 19 198 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0621 ordered_query0555 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0073
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 8 18 9 198 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1281 ordered_query1215 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 18 8 9 8 1 34 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1291 ordered_query0545 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1362 (by decide +kernel) )) scalar065_10)

theorem coefficient_0577_0577 :
    rowColumnCheck integerGrams directData pair0577 577 = true :=
  row_decoded_column integerGrams directData pair0577 pair0577 577 pair_query0577.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0577 pair0577 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0577
    pair0577 9 19 9 19 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0577.permutations pair_query0577.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0577 pair0577 577 577 206 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0577 pair_query0577 holo_map206
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 19 19 0 0 9 19 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0612 ordered_query1292 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0622 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 19 9
    19 206 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0622 ordered_query0622 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 9 19 9 206 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1282
    ordered_query1282 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 19 9 9 0 0 19 9 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1292 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1282 (by decide +kernel) )) scalar056_13)

theorem coefficient_0577_0631 :
    rowColumnCheck integerGrams directData pair0577 631 = true :=
  row_decoded_column integerGrams directData pair0577 pair0631 631 pair_query0631.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0577 pair0631 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0577 pair0631 9 19 10 16 0 0 0 0 0 pair_query0577.permutations pair_query0631.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0577 pair0631 577 631 206 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0577 pair_query0631 holo_map206 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 10
    16 19 128 1 32 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0613 ordered_query1091 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1284 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 16 10 19 78 3 2 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0619 ordered_query0689 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 10 16 9 78 3 10 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1283 ordered_query1081 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 16 10 9 128 1 14 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1289 ordered_query0679
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0582 (by decide +kernel) )) scalar065_10)

theorem coefficient_0577_0688 :
    rowColumnCheck integerGrams directData pair0577 688 = true :=
  row_decoded_column integerGrams directData pair0577 pair0688 688 pair_query0688.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0577 pair0688 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0577
    pair0688 9 19 11 17 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0577.permutations pair_query0688.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0577 pair0688 577 688 206 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0577 pair_query0688
    holo_map206 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 11 17 19 136 1 22 24 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0614 ordered_query1158 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0904 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    17 11 19 70 2 2 4 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0620 ordered_query0756 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 11 17 9 70 2 13 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1284
    ordered_query1148 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0375 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 17 11 9 136 1 34 32 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1290 ordered_query0746 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1392
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0577_0853 :
    rowColumnCheck integerGrams directData pair0577 853 = true :=
  row_decoded_column integerGrams directData pair0577 pair0853 853 pair_query0853.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0577 pair0853 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0577 pair0853 9 19 14 20 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0577.permutations
    pair_query0853.permutations (row_hnum_of_cached_queries integerGrams directData pair0577 pair0853 577 853 206 3 3 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0577
    pair_query0853 holo_map206 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 14 20 19 132 2 23 11 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0617 ordered_query1359 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0655 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    20 14 19 74 3 5 3 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0623 ordered_query0957 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 14 20 9 74 3 10 13 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1287
    ordered_query1349 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 20 14 9 132 2 2 26 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1293 ordered_query0947 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0082
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0577_1385 :
    rowColumnCheck integerGrams directData pair0577 1385 = true :=
  row_decoded_column integerGrams directData pair0577 pair1385 1385 pair_query1385.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0577 pair1385 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0577
    pair1385 9 19 25 35 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0577.permutations pair_query1385.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0577 pair1385 577 1385 206 3 3 7 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0577 pair_query1385 holo_map206
    holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 25 35 19 230 3 4 17 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0628 ordered_query2364 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 35 25 19 40 2 3 22 28 1
    (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0638 ordered_query1694 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 25 35 9 40 2 27 12 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1298
    ordered_query2354 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0768 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 35 25 9 230 3 14 9 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1308 ordered_query1684 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0261
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0577_1502 :
    rowColumnCheck integerGrams directData pair0577 1502 = true :=
  row_decoded_column integerGrams directData pair0577 pair1502 1502 pair_query1502.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0577 pair1502 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0577 pair1502 9 19 28 32 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0577.permutations
    pair_query1502.permutations (row_hnum_of_cached_queries integerGrams directData pair0577 pair1502 577 1502 206 3 3 8 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0577
    pair_query1502 holo_map206 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 28 32 19 42 2 3 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0631 ordered_query2163 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    32 28 19 228 3 4 15 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0635 ordered_query1895 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 28 32 9 228 3 16 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1301 ordered_query2153 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    32 28 9 42 2 23 12 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1305 ordered_query1885 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0656 (by decide +kernel) )) scalar056_02)

theorem coefficient_0578_0088 :
    rowColumnCheck integerGrams directData pair0578 88 = true :=
  row_decoded_column integerGrams directData pair0578 pair0088 88 pair_query0088.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0578 pair0088 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0578 pair0088 9 20 1 22 0 0 0 0 0 pair_query0578.permutations pair_query0088.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0578 pair0088 578 88 74 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0578 pair_query0088 holo_map074 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 1 22
    20 68 1 11 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0604 ordered_query1494 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0474 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 22 1 20 14 3 5 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0625 ordered_query0087 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 1 22 9 14 3 11 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1341 ordered_query1483 mixed_map014 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 22 1 9 68 1 24 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1362 ordered_query0076 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0961 (by decide +kernel) )) scalar065_10)

theorem coefficient_0578_0341 :
    rowColumnCheck integerGrams directData pair0578 341 = true :=
  row_decoded_column integerGrams directData pair0578 pair0341 341 pair_query0341.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0578 pair0341 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0578
    pair0341 9 20 5 21 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0578.permutations pair_query0341.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0578 pair0341 578 341 74 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0578 pair_query0341
    holo_map074 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 5 21 20 64 1 21 24 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0608 ordered_query1427 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0864 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    21 5 20 10 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0624 ordered_query0355 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 5 21 9 10 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1345
    ordered_query1416 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 21 5 9 64 1 34 31 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1361 ordered_query0344 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1391
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0578_0578 :
    rowColumnCheck integerGrams directData pair0578 578 = true :=
  row_decoded_column integerGrams directData pair0578 pair0578 578 pair_query0578.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0578 pair0578 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0578
    pair0578 9 20 9 20 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0578.permutations pair_query0578.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0578 pair0578 578 578 74 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0578 pair_query0578 holo_map074
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 20 20 0 0 9 20 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0612 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0623 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 20 9
    20 74 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0623 ordered_query0623 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 9 20 9 74 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1349
    ordered_query1349 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 9 9 0 0 20 9 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1360 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1349 (by decide +kernel) )) scalar056_13)

theorem coefficient_0578_0743 :
    rowColumnCheck integerGrams directData pair0578 743 = true :=
  row_decoded_column integerGrams directData pair0578 pair0743 743 pair_query0743.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0578 pair0743 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0578 pair0743 9 20 12 17 0 0 0 0 0 pair_query0578.permutations pair_query0743.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0578 pair0743 578 743 74 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0578 pair_query0743 holo_map074 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 12
    17 20 12 2 21 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0615 ordered_query1159 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0590 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 17 12 20 70 2 2 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0620 ordered_query0824 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0065
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 12 17 9 70 2 18 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1352 ordered_query1148 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 17 12 9 12 2 11 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1357 ordered_query0813 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0332 (by decide +kernel) )) scalar065_10)

theorem coefficient_0578_0796 :
    rowColumnCheck integerGrams directData pair0578 796 = true :=
  row_decoded_column integerGrams directData pair0578 pair0796 796 pair_query0796.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0578 pair0796 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0578 pair0796 9 20 13 16 0 0 0 0 0 pair_query0578.permutations pair_query0796.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0578 pair0796 578 796 74 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0578 pair_query0796 holo_map074 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 13
    16 20 4 1 21 4 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0616 ordered_query1092 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0844 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 16 13 20 78 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0619 ordered_query0891 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0042
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 13 16 9 78 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1353 ordered_query1081 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 16 13 9 4 1 14 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1356 ordered_query0880 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0591 (by decide +kernel) )) scalar065_10)

theorem coefficient_0578_0852 :
    rowColumnCheck integerGrams directData pair0578 852 = true :=
  row_decoded_column integerGrams directData pair0578 pair0852 852 pair_query0852.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0578 pair0852 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0578 pair0852 9 20 14 19 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0578.permutations
    pair_query0852.permutations (row_hnum_of_cached_queries integerGrams directData pair0578 pair0852 578 852 74 3 5 3 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0578
    pair_query0852 holo_map074 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 14 19 20 132 2 23 2 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0617 ordered_query1293 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0646 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    19 14 20 206 3 3 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0622 ordered_query0958 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 14 19 9 206 3 12 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1354 ordered_query1282 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    19 14 9 132 2 11 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1359 ordered_query0947 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0334 (by decide +kernel) )) scalar056_02)

theorem coefficient_0578_0903 :
    rowColumnCheck integerGrams directData pair0578 903 = true :=
  row_decoded_column integerGrams directData pair0578 pair0903 903 pair_query0903.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0578 pair0903 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0578
    pair0903 9 20 15 18 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0578.permutations pair_query0903.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0578 pair0903 578 903 74 3 5 4 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0578 pair_query0903 holo_map074
    holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 15 18 20 140 2 22 2 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0618 ordered_query1226 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0618 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 18 15 20 198 3 4 6 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0621 ordered_query1025 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0078
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 15 18 9 198 3 12 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1355 ordered_query1215
    mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 18 15 9 140 2 11 27 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1358 ordered_query1014 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0335 (by decide +kernel) )) scalar056_06)

theorem coefficient_0578_1344 :
    rowColumnCheck integerGrams directData pair0578 1344 = true :=
  row_decoded_column integerGrams directData pair0578 pair1344 1344 pair_query1344.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0578 pair1344 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0578 pair1344 9 20 24 36 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0578.permutations
    pair_query1344.permutations (row_hnum_of_cached_queries integerGrams directData pair0578 pair1344 578 1344 74 3 5 7 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0578
    pair_query1344 holo_map074 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 24 36 20 102 2 2 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0627 ordered_query2432 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    36 24 20 44 3 5 14 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0639 ordered_query1628 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 24 36 9 44 3 17 13 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1364
    ordered_query2421 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 36 24 9 102 2 22 11 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1376 ordered_query1617 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0578_1539 :
    rowColumnCheck integerGrams directData pair0578 1539 = true :=
  row_decoded_column integerGrams directData pair0578 pair1539 1539 pair_query1539.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0578 pair1539 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0578
    pair1539 9 20 29 31 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0578.permutations pair_query1539.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0578 pair1539 578 1539 74 3 5 8 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0578 pair_query1539 holo_map074
    holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 29 31 20 46 3 5 16 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0632 ordered_query2097 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 31 29 20 100 2 2 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0634 ordered_query1963 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 29 31 9 100 2 26 11 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1369
    ordered_query2086 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0739 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 31 29 9 46 3 15 13 18
    (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1371 ordered_query1952 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0579_0017 :
    rowColumnCheck integerGrams directData pair0579 17 = true :=
  row_decoded_column integerGrams directData pair0579 pair0017 17 pair_query0017.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0579 pair0017 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0579 pair0017 9 21 0 17 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0579.permutations
    pair_query0017.permutations (row_hnum_of_cached_queries integerGrams directData pair0579 pair0017 579 17 10 2 3 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0579
    pair_query0017 holo_map010 holo_dim2 holo_nums2 entry_holo2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 0 17 21 76 2 17 2 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0603 ordered_query1160 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0478 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    17 0 21 70 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0620 ordered_query0021 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 0 17 9 70 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query1407
    ordered_query1148 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 17 0 9 76 2 11 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1424 ordered_query0009 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0308
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0579_0082 :
    rowColumnCheck integerGrams directData pair0579 82 = true :=
  row_decoded_column integerGrams directData pair0579 pair0082 82 pair_query0082.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0579 pair0082 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0579 pair0082 9 21 1 16 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0579.permutations
    pair_query0082.permutations (row_hnum_of_cached_queries integerGrams directData pair0579 pair0082 579 82 10 2 3 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0579
    pair_query0082 holo_map010 holo_dim2 holo_nums2 entry_holo2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 1 16 21 68 1 11 4 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0604 ordered_query1093 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0444 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    16 1 21 78 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0619 ordered_query0088 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 1 16 9 78 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1408
    ordered_query1081 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 16 1 9 68 1 14 1 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1423 ordered_query0076 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0561
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0579_0150 :
    rowColumnCheck integerGrams directData pair0579 150 = true :=
  row_decoded_column integerGrams directData pair0579 pair0150 150 pair_query0150.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0579 pair0150 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0579 pair0150 9 21 2 19 0 0 0 0 0 pair_query0579.permutations pair_query0150.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0579 pair0150 579 150 10 2 3 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0579 pair_query0150 holo_map010 holo_dim2 holo_nums2 entry_holo2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 2 19
    21 196 2 19 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0605 ordered_query1294 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0534 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 19 2 21 206 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0622 ordered_query0155 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 2 19 9 206 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1409 ordered_query1282 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 19 2 9 196 2 11 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1426 ordered_query0143 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0316 (by decide +kernel) )) scalar065_10)

theorem coefficient_0579_0213 :
    rowColumnCheck integerGrams directData pair0579 213 = true :=
  row_decoded_column integerGrams directData pair0579 pair0213 213 pair_query0213.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0579 pair0213 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0579 pair0213 9 21 3 18 0 0 0 0 0 pair_query0579.permutations pair_query0213.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0579 pair0213 579 213 10 2 3 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0579 pair_query0213 holo_map010 holo_dim2 holo_nums2 entry_holo2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 3 18
    21 204 2 18 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0606 ordered_query1227 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0506 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 18 3 21 198 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0621 ordered_query0222 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 3 18 9 198 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1410 ordered_query1215 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 18 3 9 204 2 11 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1425 ordered_query0210 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0317 (by decide +kernel) )) scalar065_10)

theorem coefficient_0579_0340 :
    rowColumnCheck integerGrams directData pair0579 340 = true :=
  row_decoded_column integerGrams directData pair0579 pair0340 340 pair_query0340.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0579 pair0340 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0579 pair0340 9 21 5 20 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0579.permutations
    pair_query0340.permutations (row_hnum_of_cached_queries integerGrams directData pair0579 pair0340 579 340 10 2 3 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0579
    pair_query0340 holo_map010 holo_dim2 holo_nums2 entry_holo2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 5 20 21 64 1 21 34 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0608 ordered_query1361 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0874 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 20 5 21 74 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0623 ordered_query0356 mixed_map074
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 5 20 9 74 3 12 13 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1412 ordered_query1349 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 20 5 9 64 1 24 31 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1427 ordered_query0344 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0991 (by decide +kernel) )) scalar063_00)

theorem coefficient_0579_0579 :
    rowColumnCheck integerGrams directData pair0579 579 = true :=
  row_decoded_column integerGrams directData pair0579 pair0579 579 pair_query0579.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0579 pair0579 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0579
    pair0579 9 21 9 21 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0579.permutations pair_query0579.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0579 pair0579 579 579 10 2 3 3 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0579 pair_query0579 holo_map010 holo_dim2
    holo_nums2 entry_holo2_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 21 21 0 0 9 21 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0612
    ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0624 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 21 9 21 10 2 3 3 28 1
    1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0624 ordered_query0624 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0087
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 9 21 9 10 2 12 12 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1416 ordered_query1416 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 9 9 0 0 21 9 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1428 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1416 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0579_0802 :
    rowColumnCheck integerGrams directData pair0579 802 = true :=
  row_decoded_column integerGrams directData pair0579 pair0802 802 pair_query0802.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0579 pair0802 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0579 pair0802 9 21 13 22 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0579.permutations
    pair_query0802.permutations (row_hnum_of_cached_queries integerGrams directData pair0579 pair0802 579 802 10 2 3 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0579
    pair_query0802 holo_map010 holo_dim2 holo_nums2 entry_holo2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 13 22 21 4 1 21 34 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0616 ordered_query1495 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0874 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    22 13 21 14 3 5 6 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0625 ordered_query0892 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 13 22 9 14 3 12 13 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1420
    ordered_query1483 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 22 13 9 4 1 24 31 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1429 ordered_query0880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0991
    (by decide +kernel) )) scalar063_00)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
