/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/ColumnBatches/Batch002.coefficient_0331_0268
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0331_0268 :
    rowColumnCheck integerGrams directData pair0331 268 = true :=
  row_decoded_column integerGrams directData pair0331 pair0268 268 pair_query0268.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0331 pair0268 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0331 pair0268 5 11 4 10 0 0 0 0 0 pair_query0331.permutations pair_query0268.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0331 pair0268 331 268 200 2 13 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0331 pair_query0268 holo_map200 holo_dim2 holo_nums2 entry_holo2_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    4 10 11 8 1 11 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0339 ordered_query0681 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0462 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 10 4 11 192 2 27 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0345 ordered_query0279 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0780 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 4 10 5 192 2 21 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0741 ordered_query0675 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0610 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 10 4 5 8 1 32 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0747 ordered_query0273 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0331_0331 :
    rowColumnCheck integerGrams directData pair0331 331 = true :=
  row_decoded_column integerGrams directData pair0331 pair0331 331 pair_query0331.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0331 pair0331 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0331
    pair0331 5 11 5 11 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query0331.permutations pair_query0331.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0331 pair0331 331 331 200 2 13 13 14 1 1 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query0331 pair_query0331 holo_map200
    holo_dim2 holo_nums2 entry_holo2_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 11 11 0 0 5 11 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query0340 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 11 5
    11 200 2 26 26 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query0346 ordered_query0346 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0754 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 5 11 5 200 2 23 23 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query0742
    ordered_query0742 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0667 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 5 5 0 0 11 5 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query0748 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_0742 (by decide +kernel) )) scalar056_15)

theorem coefficient_0331_0389 :
    rowColumnCheck integerGrams directData pair0331 389 = true :=
  row_decoded_column integerGrams directData pair0331 pair0389 389 pair_query0389.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0331 pair0389 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0331 pair0389 5 11 6 8 0 0 0 0 0 pair_query0331.permutations pair_query0389.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0331 pair0389 331 389 200 2 13 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0331 pair_query0389 holo_map200 holo_dim2 holo_nums2 entry_holo2_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    6 8 11 128 1 31 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0341 ordered_query0547 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1242 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 8 6 11 72 2 25 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0343 ordered_query0413 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0726 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 6 8 5 72 2 23 20 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0743 ordered_query0541 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0664 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 8 6 5 128 1 12 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0745 ordered_query0407 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0501 (by decide +kernel) )) scalar065_10)

theorem coefficient_0331_0450 :
    rowColumnCheck integerGrams directData pair0331 450 = true :=
  row_decoded_column integerGrams directData pair0331 pair0450 450 pair_query0450.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0331 pair0450 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0331 pair0450 5 11 7 9 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query0331.permutations
    pair_query0450.permutations (row_hnum_of_cached_queries integerGrams directData pair0331 pair0450 331 450 200 2 13 12 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query0331
    pair_query0450 holo_map200 holo_dim2 holo_nums2 entry_holo2_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 7 9 11 136 1 21 22 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070)
    IntegerQuarticData.mixed1 ordered_query0342 ordered_query0614 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0862 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    9 7 11 64 1 31 33 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0344 ordered_query0480 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 7 9 5 64 1 23 21 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0744
    ordered_query0608 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0941 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 9 7 5 136 1 32 31 40 (-1) (-1)
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0746 ordered_query0474 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1311
    (by decide +kernel) )) scalar056_11)

theorem coefficient_0331_1057 :
    rowColumnCheck integerGrams directData pair0331 1057 = true :=
  row_decoded_column integerGrams directData pair0331 pair1057 1057 pair_query1057.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0331 pair1057 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0331
    pair1057 5 11 18 22 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0331.permutations pair_query1057.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0331 pair1057 331 1057 200 2 13 2 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0331 pair_query1057 holo_map200
    holo_dim2 holo_nums2 entry_holo2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 18 22 11 134 3 4 13 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0353 ordered_query1485 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 22 18 11 78 3 5 9 18 (-1)
    1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0357 ordered_query1217 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 18 22 5 78 3 4 13 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0755 ordered_query1479
    mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 22 18 5 134 3 5 9 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0759 ordered_query1211 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) )) scalar063_01)

theorem coefficient_0331_1379 :
    rowColumnCheck integerGrams directData pair0331 1379 = true :=
  row_decoded_column integerGrams directData pair0331 pair1379 1379 pair_query1379.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0331 pair1379 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0331
    pair1379 5 11 25 29 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0331.permutations pair_query1379.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0331 pair1379 331 1379 200 2 13 3 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0331 pair_query1379 holo_map200
    holo_dim2 holo_nums2 entry_holo2_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 25 29 11 166 3 4 13 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0360 ordered_query1954 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 29 25 11 110 3 5 9 18 (-1)
    1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0364 ordered_query1686 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 25 29 5 110 3 4 13 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0762 ordered_query1948
    mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 29 25 5 166 3 5 9 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0766 ordered_query1680 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) )) scalar063_01)

theorem coefficient_0331_1652 :
    rowColumnCheck integerGrams directData pair0331 1652 = true :=
  row_decoded_column integerGrams directData pair0331 pair1652 1652 pair_query1652.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0331 pair1652 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0331
    pair1652 5 11 32 36 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0331.permutations pair_query1652.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0331 pair1652 331 1652 200 2 13 4 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0331 pair_query1652 holo_map200
    holo_dim2 holo_nums2 entry_holo2_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 32 36 11 164 3 4 13 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0367 ordered_query2423 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 36 32 11 108 3 5 9 18 (-1)
    1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0371 ordered_query2155 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 32 36 5 108 3 4 13 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0769 ordered_query2417
    mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 36 32 5 164 3 5 9 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0773 ordered_query2149 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) )) scalar063_01)

theorem coefficient_0331_1876 :
    rowColumnCheck integerGrams directData pair0331 1876 = true :=
  row_decoded_column integerGrams directData pair0331 pair1876 1876 pair_query1876.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0331 pair1876 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0331
    pair1876 5 11 39 43 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0331.permutations pair_query1876.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0331 pair1876 331 1876 200 2 13 5 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0331 pair_query1876 holo_map200
    holo_dim2 holo_nums2 entry_holo2_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 39 43 11 133 3 4 13 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0374 ordered_query2892 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 43 39 11 77 3 5 9 18 (-1)
    1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0378 ordered_query2624 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 39 43 5 77 3 4 13 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0776 ordered_query2886
    mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 43 39 5 133 3 5 9 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0780 ordered_query2618 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) )) scalar063_01)

theorem coefficient_0331_2111 :
    rowColumnCheck integerGrams directData pair0331 2111 = true :=
  row_decoded_column integerGrams directData pair0331 pair2111 2111 pair_query2111.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0331 pair2111 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0331
    pair2111 5 11 49 53 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0331.permutations pair_query2111.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0331 pair2111 331 2111 200 2 13 6 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0331 pair_query2111 holo_map200
    holo_dim2 holo_nums2 entry_holo2_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 49 53 11 149 3 4 13 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0384 ordered_query3562 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 53 49 11 93 3 5 9 18 (-1)
    1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0388 ordered_query3294 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 49 53 5 93 3 4 13 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0786 ordered_query3556
    mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 53 49 5 149 3 5 9 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0790 ordered_query3288 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) )) scalar063_01)

theorem coefficient_0331_2246 :
    rowColumnCheck integerGrams directData pair0331 2246 = true :=
  row_decoded_column integerGrams directData pair0331 pair2246 2246 pair_query2246.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0331 pair2246 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0331
    pair2246 5 11 59 63 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0331.permutations pair_query2246.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0331 pair2246 331 2246 200 2 13 7 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0331 pair_query2246 holo_map200
    holo_dim2 holo_nums2 entry_holo2_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 59 63 11 148 3 4 13 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0394 ordered_query4232 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 63 59 11 92 3 5 9 18 (-1)
    1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0398 ordered_query3964 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 59 63 5 92 3 4 13 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0796 ordered_query4226
    mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 63 59 5 148 3 5 9 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0800 ordered_query3958 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) )) scalar063_01)

theorem coefficient_0332_0009 :
    rowColumnCheck integerGrams directData pair0332 9 = true :=
  row_decoded_column integerGrams directData pair0332 pair0009 9 pair_query0009.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0332 pair0009 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0332 pair0009 5 12 0 9 0 0 0 0 0 pair_query0332.permutations pair_query0009.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0332 pair0009 332 9 76 2 11 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0332 pair_query0009 holo_map076 holo_dim2 holo_nums2 entry_holo2_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 0 9
    12 12 2 17 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0335 ordered_query0615 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0497 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 9 0 12 64 1 31 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0344 ordered_query0012 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1240 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 12 0 9 5 64 1 10 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0804 ordered_query0608 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0421 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 9 0 5 12 2 24 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0813 ordered_query0005 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0672 (by decide +kernel) )) scalar065_10)

theorem coefficient_0332_0074 :
    rowColumnCheck integerGrams directData pair0332 74 = true :=
  row_decoded_column integerGrams directData pair0332 pair0074 74 pair_query0074.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0332 pair0074 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0332 pair0074 5 12 1 8 0 0 0 0 0 pair_query0332.permutations pair_query0074.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0332 pair0074 332 74 76 2 11 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0332 pair_query0074 holo_map076 holo_dim2 holo_nums2 entry_holo2_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1
    8 12 4 1 11 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0336 ordered_query0548 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0460 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 8 1 12 72 2 25 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0343 ordered_query0079 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0701 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 12 1 8 5 72 2 10 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0805 ordered_query0541 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 8 1 5 4 1 30 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0812 ordered_query0072 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1201 (by decide +kernel) )) scalar065_10)

theorem coefficient_0332_0142 :
    rowColumnCheck integerGrams directData pair0332 142 = true :=
  row_decoded_column integerGrams directData pair0332 pair0142 142 pair_query0142.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0332 pair0142 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0332
    pair0142 5 12 2 11 (-181455657647865285794310501300) 34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165 pair_query0332.permutations pair_query0142.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0332 pair0142 332 142 76 2 11 8 14 (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0332 pair_query0142 holo_map076
    holo_dim2 holo_nums2 entry_holo2_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 2 11 12 132 2 19 21 28 (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
    ordered_query0337 ordered_query0749 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0553 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 11 2 12 200 2 26 1 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0346 ordered_query0146 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0729
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 2 11 5 200 2 10 23 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0806 ordered_query0742 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0303 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 11 2 5 132 2 24 8 28 1 (-1) (-34243527198477718498674462165)
    34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0815 ordered_query0139 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0680 (by decide +kernel) )) scalar056_08)

theorem coefficient_0332_0205 :
    rowColumnCheck integerGrams directData pair0332 205 = true :=
  row_decoded_column integerGrams directData pair0332 pair0205 205 pair_query0205.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0332 pair0205 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0332 pair0205 5 12 3 10 181455657647865285794310501300 (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165) pair_query0332.permutations
    pair_query0205.permutations (row_hnum_of_cached_queries integerGrams directData pair0332 pair0205 332 205 76 2 11 9 14 (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0332
    pair_query0205 holo_map076 holo_dim2 holo_nums2 entry_holo2_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 3 10 12 140 2 18 21 28 (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query0338 ordered_query0682 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0525 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    10 3 12 192 2 27 1 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0345 ordered_query0213 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0757 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 3 10 5 192 2 10 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0807
    ordered_query0675 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 10 3 5 140 2 24 9 28 1 (-1)
    34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0814 ordered_query0206 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0681
    (by decide +kernel) )) scalar056_03)

theorem coefficient_0332_0271 :
    rowColumnCheck integerGrams directData pair0332 271 = true :=
  row_decoded_column integerGrams directData pair0332 pair0271 271 pair_query0271.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0332 pair0271 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0332 pair0271 5 12 4 13 (-184442809528552495319483134050) 56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365 pair_query0332.permutations
    pair_query0271.permutations (row_hnum_of_cached_queries integerGrams directData pair0332 pair0271 332 271 76 2 11 10 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0332 pair_query0271 holo_map076 holo_dim2 holo_nums2 entry_holo2_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 4 13 12 8 1 11 13 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query0339 ordered_query0883 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0453 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 13 4 12 68 1 21 20 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0348 ordered_query0280 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0860 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 4 13 5 68 1 30 31 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0808 ordered_query0876 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1231 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 13 4 5 8 1 3 1 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0817 ordered_query0273 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0121 (by decide +kernel) )) scalar056_09)

theorem coefficient_0332_0332 :
    rowColumnCheck integerGrams directData pair0332 332 = true :=
  row_decoded_column integerGrams directData pair0332 pair0332 332 pair_query0332.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0332 pair0332 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0332 pair0332 5 12 5 12 189990869593946265238772052675 (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980) pair_query0332.permutations
    pair_query0332.permutations (row_hnum_of_cached_queries integerGrams directData pair0332 pair0332 332 332 76 2 11 11 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0332
    pair_query0332 holo_map076 holo_dim2 holo_nums2 entry_holo2_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 12 12 0 0 5 12 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0340 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0347 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 12 5 12 76 2 21 21 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query0347 ordered_query0347 mixed_map076 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0609 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 5 12 5 76 2 24 24 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320
    IntegerQuarticData.mixed2 ordered_query0809 ordered_query0809 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0696 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    12 5 5 0 0 12 5 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query0816 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0809 (by decide +kernel) )) scalar056_14)

theorem coefficient_0332_0396 :
    rowColumnCheck integerGrams directData pair0332 396 = true :=
  row_decoded_column integerGrams directData pair0332 pair0396 396 pair_query0396.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0332 pair0396 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0332 pair0396 5 12 6 15 0 0 0 0 0 pair_query0332.permutations pair_query0396.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0332 pair0396 332 396 76 2 11 12 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0332 pair_query0396 holo_map076 holo_dim2 holo_nums2 entry_holo2_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    5 6 15 12 128 1 31 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0341 ordered_query1017 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1253 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 15 6 12 204 2 22 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0350 ordered_query0414 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0637 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 6 15 5 204 2 24 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0810 ordered_query1010 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0699 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 15 6 5 128 1 3 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0819 ordered_query0407 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0141 (by decide +kernel) )) scalar065_10)

theorem coefficient_0332_0455 :
    rowColumnCheck integerGrams directData pair0332 455 = true :=
  row_decoded_column integerGrams directData pair0332 pair0455 455 pair_query0455.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0332 pair0455 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0332 pair0455 5 12 7 14 0 0 0 0 0 pair_query0332.permutations pair_query0455.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0332 pair0455 332 455 76 2 11 13 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0332 pair_query0455 holo_map076 holo_dim2 holo_nums2 entry_holo2_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    5 7 14 12 136 1 21 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0342 ordered_query0950 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0853 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 14 7 12 196 2 23 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0349 ordered_query0481 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0665 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 7 14 5 196 2 24 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0811 ordered_query0943 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0698 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 14 7 5 136 1 3 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0818 ordered_query0474 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0151 (by decide +kernel) )) scalar065_10)

theorem coefficient_0332_1007 :
    rowColumnCheck integerGrams directData pair0332 1007 = true :=
  row_decoded_column integerGrams directData pair0332 pair1007 1007 pair_query1007.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0332 pair1007 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0332 pair1007 5 12 17 21 0 0 0 0 0 pair_query0332.permutations pair_query1007.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0332 pair1007 332 1007 76 2 11 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0332 pair_query1007 holo_map076 holo_dim2 holo_nums2 entry_holo2_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    17 21 12 6 2 2 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0352 ordered_query1419 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 21 17 12 74 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0356 ordered_query1151 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 17 21 5 74 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0821 ordered_query1412 mixed_map074 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 21 17 5 6 2 9 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0825 ordered_query1144 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0332_1336 :
    rowColumnCheck integerGrams directData pair0332 1336 = true :=
  row_decoded_column integerGrams directData pair0332 pair1336 1336 pair_query1336.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0332 pair1336 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0332 pair1336 5 12 24 28 0 0 0 0 0 pair_query0332.permutations pair_query1336.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0332 pair1336 332 1336 76 2 11 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0332 pair_query1336 holo_map076 holo_dim2 holo_nums2 entry_holo2_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    24 28 12 38 2 2 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0359 ordered_query1888 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 28 24 12 106 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0363 ordered_query1620 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 24 28 5 106 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0828 ordered_query1881 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 28 24 5 38 2 9 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0832 ordered_query1613 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0332_1616 :
    rowColumnCheck integerGrams directData pair0332 1616 = true :=
  row_decoded_column integerGrams directData pair0332 pair1616 1616 pair_query1616.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0332 pair1616 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0332 pair1616 5 12 31 35 0 0 0 0 0 pair_query0332.permutations pair_query1616.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0332 pair1616 332 1616 76 2 11 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0332 pair_query1616 holo_map076 holo_dim2 holo_nums2 entry_holo2_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    31 35 12 36 2 2 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0366 ordered_query2357 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 35 31 12 104 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0370 ordered_query2089 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 31 35 5 104 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0835 ordered_query2350 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 35 31 5 36 2 9 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0839 ordered_query2082
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0332_1847 :
    rowColumnCheck integerGrams directData pair0332 1847 = true :=
  row_decoded_column integerGrams directData pair0332 pair1847 1847 pair_query1847.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0332 pair1847 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0332 pair1847 5 12 38 42 0 0 0 0 0 pair_query0332.permutations pair_query1847.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0332 pair1847 332 1847 76 2 11 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0332 pair_query1847 holo_map076 holo_dim2 holo_nums2 entry_holo2_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    38 42 12 5 2 2 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0373 ordered_query2826 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 42 38 12 73 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0377 ordered_query2558 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 38 42 5 73 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0842 ordered_query2819 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 42 38 5 5 2 9 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0846 ordered_query2551 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0332_2092 :
    rowColumnCheck integerGrams directData pair0332 2092 = true :=
  row_decoded_column integerGrams directData pair0332 pair2092 2092 pair_query2092.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0332 pair2092 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0332 pair2092 5 12 48 52 0 0 0 0 0 pair_query0332.permutations pair_query2092.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0332 pair2092 332 2092 76 2 11 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0332 pair_query2092 holo_map076 holo_dim2 holo_nums2 entry_holo2_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    48 52 12 21 2 2 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0383 ordered_query3496 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 52 48 12 89 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0387 ordered_query3228 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 48 52 5 89 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0852 ordered_query3489 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 52 48 5 21 2 9 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0856 ordered_query3221 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0332_2237 :
    rowColumnCheck integerGrams directData pair0332 2237 = true :=
  row_decoded_column integerGrams directData pair0332 pair2237 2237 pair_query2237.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0332 pair2237 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0332 pair2237 5 12 58 62 0 0 0 0 0 pair_query0332.permutations pair_query2237.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0332 pair2237 332 2237 76 2 11 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0332 pair_query2237 holo_map076 holo_dim2 holo_nums2 entry_holo2_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    58 62 12 20 2 2 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0393 ordered_query4166 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 62 58 12 88 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0397 ordered_query3898 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 58 62 5 88 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0862 ordered_query4159 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 62 58 5 20 2 9 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0866 ordered_query3891
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0333_0008 :
    rowColumnCheck integerGrams directData pair0333 8 = true :=
  row_decoded_column integerGrams directData pair0333 pair0008 8 pair_query0008.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair0008 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0333 pair0008 5 13 0 8 0 0 0 0 0 pair_query0333.permutations pair_query0008.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0333 pair0008 333 8 68 1 11 0 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0333 pair_query0008 holo_map068 holo_dim1 holo_nums1 entry_holo1_0220 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 0 8
    13 12 2 17 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0335 ordered_query0549 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0496 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 8 0 13 72 2 25 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0343 ordered_query0013 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0700 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 13 0 8 5 72 2 17 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0871 ordered_query0541 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0496 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 8 0 5 12 2 25 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0879 ordered_query0005 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0700 (by decide +kernel) )) scalar065_10)

theorem coefficient_0333_0075 :
    rowColumnCheck integerGrams directData pair0333 75 = true :=
  row_decoded_column integerGrams directData pair0333 pair0075 75 pair_query0075.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair0075 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0333 pair0075 5 13 1 9 0 0 0 0 0 pair_query0333.permutations pair_query0075.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0333 pair0075 333 75 68 1 11 1 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0333 pair_query0075 holo_map068 holo_dim1 holo_nums1 entry_holo1_0221 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1
    9 13 4 1 11 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0336 ordered_query0616 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0461 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 9 1 13 64 1 31 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0344 ordered_query0080 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1241 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 13 1 9 5 64 1 11 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0872 ordered_query0608 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0461 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9 1 5 4 1 31 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0880 ordered_query0072 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1241 (by decide +kernel) )) scalar065_10)

theorem coefficient_0333_0141 :
    rowColumnCheck integerGrams directData pair0333 141 = true :=
  row_decoded_column integerGrams directData pair0333 pair0141 141 pair_query0141.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair0141 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0333 pair0141 5 13 2 10 0 0 0 0 0 pair_query0333.permutations pair_query0141.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0333 pair0141 333 141 68 1 11 2 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0333 pair_query0141 holo_map068 holo_dim1 holo_nums1 entry_holo1_0222 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 2
    10 13 132 2 19 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0337 ordered_query0683 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0554 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 10 2 13 192 2 27 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0345 ordered_query0147 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0764 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 2 10 5 192 2 19 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0873 ordered_query0675 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0554 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 10 2 5 132 2 27 8 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0881 ordered_query0139
    mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0764 (by decide +kernel) )) scalar065_10)

theorem coefficient_0333_0206 :
    rowColumnCheck integerGrams directData pair0333 206 = true :=
  row_decoded_column integerGrams directData pair0333 pair0206 206 pair_query0206.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair0206 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0333 pair0206 5 13 3 11 0 0 0 0 0 pair_query0333.permutations pair_query0206.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0333 pair0206 333 206 68 1 11 3 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0333 pair_query0206 holo_map068 holo_dim1 holo_nums1 entry_holo1_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 3
    11 13 140 2 18 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0338 ordered_query0750 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0527 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 11 3 13 200 2 26 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0346 ordered_query0214 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0737 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 3 11 5 200 2 18 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0874 ordered_query0742 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0527 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 11 3 5 140 2 26 9 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0882 ordered_query0206
    mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0737 (by decide +kernel) )) scalar065_10)

theorem coefficient_0333_0270 :
    rowColumnCheck integerGrams directData pair0333 270 = true :=
  row_decoded_column integerGrams directData pair0333 pair0270 270 pair_query0270.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair0270 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0333 pair0270 5 13 4 12 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0333.permutations
    pair_query0270.permutations (row_hnum_of_cached_queries integerGrams directData pair0333 pair0270 333 270 68 1 11 10 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0333 pair_query0270 holo_map068 holo_dim1 holo_nums1 entry_holo1_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 4 12 13 8 1 11 3 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0339 ordered_query0817 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0443 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 12 4 13 76 2 21 20 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0347 ordered_query0281 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0608 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 4 12 5 76 2 25 24 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0875 ordered_query0809 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0724 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 12 4 5 8 1 13 1 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0883 ordered_query0273 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0521 (by decide +kernel) )) scalar065_11)

theorem coefficient_0333_0333 :
    rowColumnCheck integerGrams directData pair0333 333 = true :=
  row_decoded_column integerGrams directData pair0333 pair0333 333 pair_query0333.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair0333 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0333
    pair0333 5 13 5 13 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query0333.permutations pair_query0333.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0333 pair0333 333 333 68 1 11 11 20 (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query0333 pair_query0333 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 13 13 0 0 5 13 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query0340 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 13 5
    13 68 1 21 21 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query0348 ordered_query0348 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0861 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 5 13 5 68 1 31 31 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query0876
    ordered_query0876 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 5 5 0 0 13 5 67 1 1
    21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query0884 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_0876 (by decide +kernel) )) scalar065_14)

theorem coefficient_0333_0395 :
    rowColumnCheck integerGrams directData pair0333 395 = true :=
  row_decoded_column integerGrams directData pair0333 pair0395 395 pair_query0395.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair0395 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0333 pair0395 5 13 6 14 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query0333.permutations
    pair_query0395.permutations (row_hnum_of_cached_queries integerGrams directData pair0333 pair0395 333 395 68 1 11 12 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query0333
    pair_query0395 holo_map068 holo_dim1 holo_nums1 entry_holo1_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 6 14 13 128 1 31 23 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query0341 ordered_query0951 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    14 6 13 196 2 23 22 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0349 ordered_query0415 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0666 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 6 14 5 196 2 27 26 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0877
    ordered_query0943 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0782 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 14 6 5 128 1 33 21 40 (-1) (-1)
    22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query0885 ordered_query0407 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1341
    (by decide +kernel) )) scalar065_13)

theorem coefficient_0333_0456 :
    rowColumnCheck integerGrams directData pair0333 456 = true :=
  row_decoded_column integerGrams directData pair0333 pair0456 456 pair_query0456.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair0456 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0333 pair0456 5 13 7 15 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query0333.permutations
    pair_query0456.permutations (row_hnum_of_cached_queries integerGrams directData pair0333 pair0456 333 456 68 1 11 13 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query0333
    pair_query0456 holo_map068 holo_dim1 holo_nums1 entry_holo1_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 7 15 13 136 1 21 33 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query0342 ordered_query1018 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0873 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    15 7 13 204 2 22 23 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0350 ordered_query0482 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0639 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 7 15 5 204 2 26 27 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0878
    ordered_query1010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0755 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 15 7 5 136 1 23 31 40 (-1) (-1)
    22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query0886 ordered_query0474 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0951
    (by decide +kernel) )) scalar065_13)

theorem coefficient_0333_0957 :
    rowColumnCheck integerGrams directData pair0333 957 = true :=
  row_decoded_column integerGrams directData pair0333 pair0957 957 pair_query0957.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair0957 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0333 pair0957 5 13 16 21 0 0 0 0 0 pair_query0333.permutations pair_query0957.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0333 pair0957 333 957 68 1 11 4 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0333 pair_query0957 holo_map068 holo_dim1 holo_nums1 entry_holo1_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    16 21 13 14 3 2 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0351 ordered_query1420 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 21 16 13 74 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0356 ordered_query1085 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 16 21 5 74 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0887 ordered_query1412 mixed_map074 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 21 16 5 14 3 6 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0892 ordered_query1077 mixed_map014
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_0333_1152 :
    rowColumnCheck integerGrams directData pair0333 1152 = true :=
  row_decoded_column integerGrams directData pair0333 pair1152 1152 pair_query1152.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair1152 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0333 pair1152 5 13 20 22 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0333.permutations
    pair_query1152.permutations (row_hnum_of_cached_queries integerGrams directData pair0333 pair1152 333 1152 68 1 11 14 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0333 pair_query1152 holo_map068 holo_dim1 holo_nums1 entry_holo1_0234 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 20 22 13 10 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0355 ordered_query1487 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 22 20 13 78 3 5 12 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0357 ordered_query1353 mixed_map078
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 20 22 5 78 3 6 13 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0891 ordered_query1479 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 22 20 5 10 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0893 ordered_query1345 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_0333_1293 :
    rowColumnCheck integerGrams directData pair0333 1293 = true :=
  row_decoded_column integerGrams directData pair0333 pair1293 1293 pair_query1293.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair1293 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0333 pair1293 5 13 23 28 0 0 0 0 0 pair_query0333.permutations pair_query1293.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0333 pair1293 333 1293 68 1 11 5 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0333 pair_query1293 holo_map068 holo_dim1 holo_nums1 entry_holo1_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    23 28 13 46 3 2 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0358 ordered_query1889 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 28 23 13 106 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0363 ordered_query1554 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 23 28 5 106 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0894 ordered_query1881 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 28 23 5 46 3 6 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0899 ordered_query1546 mixed_map046
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_0333_1460 :
    rowColumnCheck integerGrams directData pair0333 1460 = true :=
  row_decoded_column integerGrams directData pair0333 pair1460 1460 pair_query1460.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair1460 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0333 pair1460 5 13 27 29 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0333.permutations
    pair_query1460.permutations (row_hnum_of_cached_queries integerGrams directData pair0333 pair1460 333 1460 68 1 11 15 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0333 pair_query1460 holo_map068 holo_dim1 holo_nums1 entry_holo1_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 27 29 13 42 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0362 ordered_query1956 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 29 27 13 110 3 5 12 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0364 ordered_query1822 mixed_map110
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 27 29 5 110 3 6 13 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0898 ordered_query1948 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 29 27 5 42 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0900 ordered_query1814 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_0333_1580 :
    rowColumnCheck integerGrams directData pair0333 1580 = true :=
  row_decoded_column integerGrams directData pair0333 pair1580 1580 pair_query1580.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair1580 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0333 pair1580 5 13 30 35 0 0 0 0 0 pair_query0333.permutations pair_query1580.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0333 pair1580 333 1580 68 1 11 6 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0333 pair_query1580 holo_map068 holo_dim1 holo_nums1 entry_holo1_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    30 35 13 44 3 2 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0365 ordered_query2358 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 35 30 13 104 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0370 ordered_query2023 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 30 35 5 104 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0901 ordered_query2350 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 35 30 5 44 3 6 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0906 ordered_query2015 mixed_map044
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_0333_1719 :
    rowColumnCheck integerGrams directData pair0333 1719 = true :=
  row_decoded_column integerGrams directData pair0333 pair1719 1719 pair_query1719.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair1719 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0333 pair1719 5 13 34 36 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0333.permutations
    pair_query1719.permutations (row_hnum_of_cached_queries integerGrams directData pair0333 pair1719 333 1719 68 1 11 16 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0333 pair_query1719 holo_map068 holo_dim1 holo_nums1 entry_holo1_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 34 36 13 40 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0369 ordered_query2425 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 36 34 13 108 3 5 12 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0371 ordered_query2291 mixed_map108
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 34 36 5 108 3 6 13 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0905 ordered_query2417 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 36 34 5 40 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0907 ordered_query2283
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_0333_1818 :
    rowColumnCheck integerGrams directData pair0333 1818 = true :=
  row_decoded_column integerGrams directData pair0333 pair1818 1818 pair_query1818.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair1818 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0333 pair1818 5 13 37 42 0 0 0 0 0 pair_query0333.permutations pair_query1818.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0333 pair1818 333 1818 68 1 11 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0333 pair_query1818 holo_map068 holo_dim1 holo_nums1 entry_holo1_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    37 42 13 13 3 2 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0372 ordered_query2827 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 42 37 13 73 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0377 ordered_query2492 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 37 42 5 73 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0908 ordered_query2819 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 42 37 5 13 3 6 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0913 ordered_query2484 mixed_map013
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_0333_1929 :
    rowColumnCheck integerGrams directData pair0333 1929 = true :=
  row_decoded_column integerGrams directData pair0333 pair1929 1929 pair_query1929.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair1929 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0333 pair1929 5 13 41 43 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0333.permutations
    pair_query1929.permutations (row_hnum_of_cached_queries integerGrams directData pair0333 pair1929 333 1929 68 1 11 17 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0333 pair_query1929 holo_map068 holo_dim1 holo_nums1 entry_holo1_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 41 43 13 9 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0376 ordered_query2894 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 43 41 13 77 3 5 12 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0378 ordered_query2760 mixed_map077
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 41 43 5 77 3 6 13 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0912 ordered_query2886 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 43 41 5 9 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0914 ordered_query2752 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_0333_2073 :
    rowColumnCheck integerGrams directData pair0333 2073 = true :=
  row_decoded_column integerGrams directData pair0333 pair2073 2073 pair_query2073.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair2073 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0333 pair2073 5 13 47 52 0 0 0 0 0 pair_query0333.permutations pair_query2073.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0333 pair2073 333 2073 68 1 11 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0333 pair_query2073 holo_map068 holo_dim1 holo_nums1 entry_holo1_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    47 52 13 29 3 2 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0382 ordered_query3497 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 52 47 13 89 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0387 ordered_query3162 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 47 52 5 89 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0918 ordered_query3489 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 52 47 5 29 3 6 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0923 ordered_query3154 mixed_map029
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_0333_2144 :
    rowColumnCheck integerGrams directData pair0333 2144 = true :=
  row_decoded_column integerGrams directData pair0333 pair2144 2144 pair_query2144.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair2144 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0333 pair2144 5 13 51 53 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0333.permutations
    pair_query2144.permutations (row_hnum_of_cached_queries integerGrams directData pair0333 pair2144 333 2144 68 1 11 18 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0333 pair_query2144 holo_map068 holo_dim1 holo_nums1 entry_holo1_0238 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 51 53 13 25 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0386 ordered_query3564 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 53 51 13 93 3 5 12 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0388 ordered_query3430 mixed_map093
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 51 53 5 93 3 6 13 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0922 ordered_query3556 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 53 51 5 25 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0924 ordered_query3422 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_0333_2228 :
    rowColumnCheck integerGrams directData pair0333 2228 = true :=
  row_decoded_column integerGrams directData pair0333 pair2228 2228 pair_query2228.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair2228 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0333 pair2228 5 13 57 62 0 0 0 0 0 pair_query0333.permutations pair_query2228.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0333 pair2228 333 2228 68 1 11 9 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0333 pair_query2228 holo_map068 holo_dim1 holo_nums1 entry_holo1_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    57 62 13 28 3 2 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0392 ordered_query4167 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 62 57 13 88 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0397 ordered_query3832 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 57 62 5 88 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0928 ordered_query4159 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 62 57 5 28 3 6 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0933 ordered_query3824 mixed_map028
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_0333_2259 :
    rowColumnCheck integerGrams directData pair0333 2259 = true :=
  row_decoded_column integerGrams directData pair0333 pair2259 2259 pair_query2259.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair2259 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0333 pair2259 5 13 61 63 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0333.permutations
    pair_query2259.permutations (row_hnum_of_cached_queries integerGrams directData pair0333 pair2259 333 2259 68 1 11 19 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0333 pair_query2259 holo_map068 holo_dim1 holo_nums1 entry_holo1_0239 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 61 63 13 24 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0396 ordered_query4234 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 63 61 13 92 3 5 12 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0398 ordered_query4100 mixed_map092
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 61 63 5 92 3 6 13 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0932 ordered_query4226 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 63 61 5 24 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0934 ordered_query4092
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_0334_0011 :
    rowColumnCheck integerGrams directData pair0334 11 = true :=
  row_decoded_column integerGrams directData pair0334 pair0011 11 pair_query0011.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0334 pair0011 23865452385123749400000000000 0 4 ((-43959003320686355992444273920) +
    ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0334 pair0011 5 14 0 11 (-43959003320686355992444273920) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) pair_query0334.permutations
    pair_query0011.permutations (row_hnum_of_cached_queries integerGrams directData pair0334 pair0011 334 11 196 2 13 0 14 1 1 (-43959003320686355992444273920) (-43959003320686355992444273920) _ _ IntegerQuarticData.holo2 pair_query0334
    pair_query0011 holo_map196 holo_dim2 holo_nums2 entry_holo2_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 0 11 14 12 2 17 23 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query0335 ordered_query0751 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0499 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    11 0 14 200 2 26 0 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query0346 ordered_query0014 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0728 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 0 11 5 200 2 17 23 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query0938
    ordered_query0742 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0499 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 11 0 5 12 2 26 0 28 1 1
    (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query0949 ordered_query0005 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0728
    (by decide +kernel) )) scalar056_10)

theorem coefficient_0334_0076 :
    rowColumnCheck integerGrams directData pair0334 76 = true :=
  row_decoded_column integerGrams directData pair0334 pair0076 76 pair_query0076.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0334 pair0076 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0334 pair0076 5 14 1 10 0 0 0 0 0 pair_query0334.permutations pair_query0076.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0334 pair0076 334 76 196 2 13 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0334 pair_query0076 holo_map196 holo_dim2 holo_nums2 entry_holo2_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1
    10 14 4 1 11 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0336 ordered_query0684 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0462 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 10 1 14 192 2 27 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0345 ordered_query0081 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0765
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 1 10 5 192 2 18 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0939 ordered_query0675 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0526 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 10 1 5 4 1 32 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0948 ordered_query0072 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0334_0140 :
    rowColumnCheck integerGrams directData pair0334 140 = true :=
  row_decoded_column integerGrams directData pair0334 pair0140 140 pair_query0140.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0334 pair0140 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0334 pair0140 5 14 2 9 0 0 0 0 0 pair_query0334.permutations pair_query0140.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0334 pair0140 334 140 196 2 13 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0334 pair_query0140 holo_map196 holo_dim2 holo_nums2 entry_holo2_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    2 9 14 132 2 19 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0337 ordered_query0617 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0555 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 9 2 14 64 1 31 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0344 ordered_query0148 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 2 9 5 64 1 12 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0940 ordered_query0608 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0501 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 9 2 5 132 2 26 8 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0947 ordered_query0139
    mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0736 (by decide +kernel) )) scalar065_10)

theorem coefficient_0334_0203 :
    rowColumnCheck integerGrams directData pair0334 203 = true :=
  row_decoded_column integerGrams directData pair0334 pair0203 203 pair_query0203.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0334 pair0203 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0334
    pair0203 5 14 3 8 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0334.permutations pair_query0203.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0334 pair0203 334 203 196 2 13 1 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0334 pair_query0203 holo_map196
    holo_dim2 holo_nums2 entry_holo2_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 3 8 14 140 2 18 20 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0338 ordered_query0550 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0524 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 8 3 14 72 2 25 9 28 (-1) 1
    (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0343 ordered_query0215 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0709
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 3 8 5 72 2 18 20 28 1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0941 ordered_query0541
    mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0524 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 8 3 5 140 2 25 9 28 1 (-1) (-36054716399599463140659507423)
    36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0946 ordered_query0206 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0709 (by decide +kernel) )) scalar056_00)

theorem coefficient_0334_0273 :
    rowColumnCheck integerGrams directData pair0334 273 = true :=
  row_decoded_column integerGrams directData pair0334 pair0273 273 pair_query0273.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0334 pair0273 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0334 pair0273 5 14 4 15 0 0 0 0 0 pair_query0334.permutations pair_query0273.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0334 pair0273 334 273 196 2 13 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0334 pair_query0273 holo_map196 holo_dim2 holo_nums2 entry_holo2_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    4 15 14 8 1 11 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0339 ordered_query1019 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0473 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 15 4 14 204 2 22 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0350 ordered_query0282 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0636 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 4 15 5 204 2 25 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0942 ordered_query1010 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0727 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 15 4 5 8 1 23 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0953 ordered_query0273 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0921 (by decide +kernel) )) scalar065_10)

theorem coefficient_0334_0334 :
    rowColumnCheck integerGrams directData pair0334 334 = true :=
  row_decoded_column integerGrams directData pair0334 pair0334 334 pair_query0334.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0334 pair0334 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0334
    pair0334 5 14 5 14 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query0334.permutations pair_query0334.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0334 pair0334 334 334 196 2 13 13 14 1 1 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query0334 pair_query0334 holo_map196
    holo_dim2 holo_nums2 entry_holo2_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 14 14 0 0 5 14 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query0340 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 14 5
    14 196 2 23 23 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query0349 ordered_query0349 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0667 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 5 14 5 196 2 26 26 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query0943
    ordered_query0943 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0754 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 5 5 0 0 14 5 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query0952 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_0943 (by decide +kernel) )) scalar056_15)

theorem coefficient_0334_0394 :
    rowColumnCheck integerGrams directData pair0334 394 = true :=
  row_decoded_column integerGrams directData pair0334 pair0394 394 pair_query0394.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0334 pair0394 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0334 pair0394 5 14 6 13 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query0334.permutations
    pair_query0394.permutations (row_hnum_of_cached_queries integerGrams directData pair0334 pair0394 334 394 196 2 13 12 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query0334
    pair_query0394 holo_map196 holo_dim2 holo_nums2 entry_holo2_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 6 13 14 128 1 31 33 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0341 ordered_query0885 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1273 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 13 6 14 68 1 21 22 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0348 ordered_query0416 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0862 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 6 13 5 68 1 32 31 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0944 ordered_query0876 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1311 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 13 6 5 128 1 23 21 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0951 ordered_query0407 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0941 (by decide +kernel) )) scalar056_11)

theorem coefficient_0334_0453 :
    rowColumnCheck integerGrams directData pair0334 453 = true :=
  row_decoded_column integerGrams directData pair0334 pair0453 453 pair_query0453.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0334 pair0453 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0334 pair0453 5 14 7 12 0 0 0 0 0 pair_query0334.permutations pair_query0453.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0334 pair0453 334 453 196 2 13 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0334 pair_query0453 holo_map196 holo_dim2 holo_nums2 entry_holo2_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    7 12 14 136 1 21 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0342 ordered_query0818 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0843 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 12 7 14 76 2 21 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0347 ordered_query0483 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0611 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 7 12 5 76 2 26 24 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0945 ordered_query0809 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0752 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 12 7 5 136 1 13 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1
    ordered_query0950 ordered_query0474 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0551 (by decide +kernel) )) scalar065_10)

theorem coefficient_0334_1104 :
    rowColumnCheck integerGrams directData pair0334 1104 = true :=
  row_decoded_column integerGrams directData pair0334 pair1104 1104 pair_query1104.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0334 pair1104 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0334
    pair1104 5 14 19 21 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0334.permutations pair_query1104.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0334 pair1104 334 1104 196 2 13 2 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0334 pair_query1104 holo_map196
    holo_dim2 holo_nums2 entry_holo2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 19 21 14 142 3 3 12 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0354 ordered_query1421 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 21 19 14 74 3 6 10 18 (-1)
    1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0356 ordered_query1287 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 19 21 5 74 3 3 12 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0957 ordered_query1412
    mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 21 19 5 142 3 6 10 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0959 ordered_query1278 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_01)

theorem coefficient_0334_1419 :
    rowColumnCheck integerGrams directData pair0334 1419 = true :=
  row_decoded_column integerGrams directData pair0334 pair1419 1419 pair_query1419.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0334 pair1419 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0334
    pair1419 5 14 26 28 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0334.permutations pair_query1419.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0334 pair1419 334 1419 196 2 13 3 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0334 pair_query1419 holo_map196
    holo_dim2 holo_nums2 entry_holo2_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 26 28 14 174 3 3 12 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0361 ordered_query1890 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 28 26 14 106 3 6 10 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0363 ordered_query1756 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 26 28 5 106 3 3 12 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0964 ordered_query1881
    mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 28 26 5 174 3 6 10 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0966 ordered_query1747 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_01)

theorem coefficient_0334_1685 :
    rowColumnCheck integerGrams directData pair0334 1685 = true :=
  row_decoded_column integerGrams directData pair0334 pair1685 1685 pair_query1685.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0334 pair1685 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0334
    pair1685 5 14 33 35 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0334.permutations pair_query1685.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0334 pair1685 334 1685 196 2 13 4 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0334 pair_query1685 holo_map196
    holo_dim2 holo_nums2 entry_holo2_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 33 35 14 172 3 3 12 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0368 ordered_query2359 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 35 33 14 104 3 6 10 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0370 ordered_query2225 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 33 35 5 104 3 3 12 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0971 ordered_query2350
    mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 35 33 5 172 3 6 10 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0973 ordered_query2216 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_01)

theorem coefficient_0334_1902 :
    rowColumnCheck integerGrams directData pair0334 1902 = true :=
  row_decoded_column integerGrams directData pair0334 pair1902 1902 pair_query1902.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0334 pair1902 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0334
    pair1902 5 14 40 42 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0334.permutations pair_query1902.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0334 pair1902 334 1902 196 2 13 5 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0334 pair_query1902 holo_map196
    holo_dim2 holo_nums2 entry_holo2_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 40 42 14 141 3 3 12 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0375 ordered_query2828 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 42 40 14 73 3 6 10 18 (-1)
    1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0377 ordered_query2694 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 40 42 5 73 3 3 12 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0978 ordered_query2819
    mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 42 40 5 141 3 6 10 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0980 ordered_query2685 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_01)

theorem coefficient_0334_2127 :
    rowColumnCheck integerGrams directData pair0334 2127 = true :=
  row_decoded_column integerGrams directData pair0334 pair2127 2127 pair_query2127.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0334 pair2127 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0334
    pair2127 5 14 50 52 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0334.permutations pair_query2127.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0334 pair2127 334 2127 196 2 13 6 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0334 pair_query2127 holo_map196
    holo_dim2 holo_nums2 entry_holo2_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 50 52 14 157 3 3 12 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0385 ordered_query3498 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 52 50 14 89 3 6 10 18 (-1)
    1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0387 ordered_query3364 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 50 52 5 89 3 3 12 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0988 ordered_query3489
    mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 52 50 5 157 3 6 10 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0990 ordered_query3355 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_01)

theorem coefficient_0334_2252 :
    rowColumnCheck integerGrams directData pair0334 2252 = true :=
  row_decoded_column integerGrams directData pair0334 pair2252 2252 pair_query2252.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0334 pair2252 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0334
    pair2252 5 14 60 62 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0334.permutations pair_query2252.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0334 pair2252 334 2252 196 2 13 7 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0334 pair_query2252 holo_map196
    holo_dim2 holo_nums2 entry_holo2_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 60 62 14 156 3 3 12 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0395 ordered_query4168 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 62 60 14 88 3 6 10 18 (-1)
    1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0397 ordered_query4034 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 60 62 5 88 3 3 12 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0998 ordered_query4159
    mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 62 60 5 156 3 6 10 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1000 ordered_query4025 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_01)

theorem coefficient_0335_0010 :
    rowColumnCheck integerGrams directData pair0335 10 = true :=
  row_decoded_column integerGrams directData pair0335 pair0010 10 pair_query0010.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0335 pair0010 23865452385123749400000000000 0 (-4) (43959003320686355992444273920 +
    (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0335
    pair0010 5 15 0 10 43959003320686355992444273920 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 pair_query0335.permutations pair_query0010.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0335 pair0010 335 10 204 2 12 0 14 1 1 43959003320686355992444273920 43959003320686355992444273920 _ _ IntegerQuarticData.holo2 pair_query0335 pair_query0010 holo_map204 holo_dim2
    holo_nums2 entry_holo2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 0 10 15 12 2 17 22 28 1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query0335
    ordered_query0685 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 10 0 15 192 2 27 0 28 1 1
    12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query0345 ordered_query0015 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0756
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 0 10 5 192 2 17 22 28 1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query1005 ordered_query0675
    mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 10 0 5 12 2 27 0 28 1 1 12875701554952160401888931520
    12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query1015 ordered_query0005 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0756 (by decide +kernel) )) scalar056_04)

theorem coefficient_0335_0077 :
    rowColumnCheck integerGrams directData pair0335 77 = true :=
  row_decoded_column integerGrams directData pair0335 pair0077 77 pair_query0077.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0335 pair0077 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0335 pair0077 5 15 1 11 0 0 0 0 0 pair_query0335.permutations pair_query0077.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0335 pair0077 335 77 204 2 12 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0335 pair_query0077 holo_map204 holo_dim2 holo_nums2 entry_holo2_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1
    11 15 4 1 11 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0336 ordered_query0752 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0463 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 11 1 15 200 2 26 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0346 ordered_query0082 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0736
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 1 11 5 200 2 19 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1006 ordered_query0742 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0555 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 11 1 5 4 1 33 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1016 ordered_query0072 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1321 (by decide +kernel) )) scalar065_10)

theorem coefficient_0335_0139 :
    rowColumnCheck integerGrams directData pair0335 139 = true :=
  row_decoded_column integerGrams directData pair0335 pair0139 139 pair_query0139.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0335 pair0139 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0335 pair0139 5 15 2 8 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0335.permutations
    pair_query0139.permutations (row_hnum_of_cached_queries integerGrams directData pair0335 pair0139 335 139 204 2 12 1 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0335
    pair_query0139 holo_map204 holo_dim2 holo_nums2 entry_holo2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 2 8 15 132 2 19 20 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0337 ordered_query0551 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0552 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    8 2 15 72 2 25 8 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0343 ordered_query0149 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0708 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 2 8 5 72 2 19 20 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1007
    ordered_query0541 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0552 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 8 2 5 132 2 25 8 28 1 (-1)
    36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1013 ordered_query0139 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0708
    (by decide +kernel) )) scalar056_12)

theorem coefficient_0335_0204 :
    rowColumnCheck integerGrams directData pair0335 204 = true :=
  row_decoded_column integerGrams directData pair0335 pair0204 204 pair_query0204.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0335 pair0204 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0335 pair0204 5 15 3 9 0 0 0 0 0 pair_query0335.permutations pair_query0204.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0335 pair0204 335 204 204 2 12 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0335 pair_query0204 holo_map204 holo_dim2 holo_nums2 entry_holo2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    3 9 15 140 2 18 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0338 ordered_query0618 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0526 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 9 3 15 64 1 31 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0344 ordered_query0216 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3 9 5 64 1 13 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1008 ordered_query0608 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0541 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 9 3 5 140 2 27 9 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1014 ordered_query0206
    mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0765 (by decide +kernel) )) scalar065_10)

theorem coefficient_0335_0272 :
    rowColumnCheck integerGrams directData pair0335 272 = true :=
  row_decoded_column integerGrams directData pair0335 pair0272 272 pair_query0272.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0335 pair0272 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0335 pair0272 5 15 4 14 0 0 0 0 0 pair_query0335.permutations pair_query0272.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0335 pair0272 335 272 204 2 12 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0335 pair_query0272 holo_map204 holo_dim2 holo_nums2 entry_holo2_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    4 14 15 8 1 11 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0339 ordered_query0953 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0463 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 14 4 15 196 2 23 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0349 ordered_query0283 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0664 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 4 14 5 196 2 25 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1009 ordered_query0943 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0726 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 14 4 5 8 1 33 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1019 ordered_query0273 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1321 (by decide +kernel) )) scalar065_10)

theorem coefficient_0335_0335 :
    rowColumnCheck integerGrams directData pair0335 335 = true :=
  row_decoded_column integerGrams directData pair0335 pair0335 335 pair_query0335.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0335 pair0335 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0335
    pair0335 5 15 5 15 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query0335.permutations pair_query0335.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0335 pair0335 335 335 204 2 12 12 14 1 1 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query0335 pair_query0335 holo_map204
    holo_dim2 holo_nums2 entry_holo2_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 15 15 0 0 5 15 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query0340 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0350 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 15 5
    15 204 2 22 22 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query0350 ordered_query0350 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0638 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 5 15 5 204 2 27 27 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query1010
    ordered_query1010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0783 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 5 5 0 0 15 5 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query1020 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1010 (by decide +kernel) )) scalar056_15)

theorem coefficient_0335_0393 :
    rowColumnCheck integerGrams directData pair0335 393 = true :=
  row_decoded_column integerGrams directData pair0335 pair0393 393 pair_query0393.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0335 pair0393 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0335 pair0393 5 15 6 12 0 0 0 0 0 pair_query0335.permutations pair_query0393.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0335 pair0393 335 393 204 2 12 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0335 pair_query0393 holo_map204 holo_dim2 holo_nums2 entry_holo2_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    6 12 15 128 1 31 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0341 ordered_query0819 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1243 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 12 6 15 76 2 21 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0347 ordered_query0417 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0610 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 6 12 5 76 2 27 24 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1011 ordered_query0809 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0780 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12 6 5 128 1 13 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1
    ordered_query1017 ordered_query0407 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0541 (by decide +kernel) )) scalar065_10)

theorem coefficient_0335_0454 :
    rowColumnCheck integerGrams directData pair0335 454 = true :=
  row_decoded_column integerGrams directData pair0335 pair0454 454 pair_query0454.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0335 pair0454 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0335 pair0454 5 15 7 13 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query0335.permutations
    pair_query0454.permutations (row_hnum_of_cached_queries integerGrams directData pair0335 pair0454 335 454 204 2 12 13 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query0335
    pair_query0454 holo_map204 holo_dim2 holo_nums2 entry_holo2_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 7 13 15 136 1 21 23 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0342 ordered_query0886 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0863 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 13 7 15 68 1 21 23 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0348 ordered_query0484 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0863 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7 13 5 68 1 33 31 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1012 ordered_query0876 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1351 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 13 7 5 136 1 33 31 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1018 ordered_query0474 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1351 (by decide +kernel) )) scalar056_11)

theorem coefficient_0335_1056 :
    rowColumnCheck integerGrams directData pair0335 1056 = true :=
  row_decoded_column integerGrams directData pair0335 pair1056 1056 pair_query1056.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0335 pair1056 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0335 pair1056 5 15 18 21 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0335.permutations
    pair_query1056.permutations (row_hnum_of_cached_queries integerGrams directData pair0335 pair1056 335 1056 204 2 12 2 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0335
    pair_query1056 holo_map204 holo_dim2 holo_nums2 entry_holo2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 18 21 15 134 3 4 12 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0353 ordered_query1422 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    21 18 15 74 3 6 9 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0356 ordered_query1221 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 18 21 5 74 3 4 12 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1023
    ordered_query1412 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 21 18 5 134 3 6 9 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1026 ordered_query1211 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117
    (by decide +kernel) )) scalar063_02)

theorem coefficient_0335_1378 :
    rowColumnCheck integerGrams directData pair0335 1378 = true :=
  row_decoded_column integerGrams directData pair0335 pair1378 1378 pair_query1378.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0335 pair1378 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0335 pair1378 5 15 25 28 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0335.permutations
    pair_query1378.permutations (row_hnum_of_cached_queries integerGrams directData pair0335 pair1378 335 1378 204 2 12 3 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0335
    pair_query1378 holo_map204 holo_dim2 holo_nums2 entry_holo2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 25 28 15 166 3 4 12 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0360 ordered_query1891 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    28 25 15 106 3 6 9 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0363 ordered_query1690 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 25 28 5 106 3 4 12 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1030
    ordered_query1881 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 28 25 5 166 3 6 9 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1033 ordered_query1680 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117
    (by decide +kernel) )) scalar063_02)

theorem coefficient_0335_1651 :
    rowColumnCheck integerGrams directData pair0335 1651 = true :=
  row_decoded_column integerGrams directData pair0335 pair1651 1651 pair_query1651.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0335 pair1651 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0335 pair1651 5 15 32 35 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0335.permutations
    pair_query1651.permutations (row_hnum_of_cached_queries integerGrams directData pair0335 pair1651 335 1651 204 2 12 4 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0335
    pair_query1651 holo_map204 holo_dim2 holo_nums2 entry_holo2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 32 35 15 164 3 4 12 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0367 ordered_query2360 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    35 32 15 104 3 6 9 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0370 ordered_query2159 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 32 35 5 104 3 4 12 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1037
    ordered_query2350 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 35 32 5 164 3 6 9 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1040 ordered_query2149 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117
    (by decide +kernel) )) scalar063_02)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
