/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First001/Proofs/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First001/Proofs/ColumnBatches/Batch003.coefficient_0078_0013
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Entries001Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Entries001Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart01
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

theorem coefficient_0078_0013 :
    rowColumnCheck integerGrams directData pair0078 13 = true :=
  row_decoded_column integerGrams directData pair0078 pair0013 13 pair_query0013.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0078 pair0013 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0078 pair0013 1 12 0 13 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0078.permutations
    pair_query0013.permutations (row_hnum_of_cached_queries integerGrams directData pair0078 pair0013 78 13 72 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0078
    pair_query0013 holo_map072 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 0 13 12 8 1 10 13 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0067 ordered_query0883 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0413 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    13 0 12 64 1 1 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0080 ordered_query0012 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 0 13 1 64 1 10 11 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1 ordered_query0804
    ordered_query0872 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0411 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 13 0 1 8 1 3 0 40 1 1
    (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0817 ordered_query0001 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0120
    (by decide +kernel) )) scalar030_05)

theorem coefficient_0078_0078 :
    rowColumnCheck integerGrams directData pair0078 78 = true :=
  row_decoded_column integerGrams directData pair0078 pair0078 78 pair_query0078.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0078 pair0078 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0078
    pair0078 1 12 1 12 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0078.permutations pair_query0078.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0078 pair0078 78 78 72 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0078 pair_query0078 holo_map072 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 12 12 0 0 1 12 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0068
    ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 12 1 12 72 2 1 1 28 1
    1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0079 ordered_query0079 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0029
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 1 12 1 72 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0805 ordered_query0805 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 1 1 0 0 12 1 67 1 1 47205546730511225992418442960
    47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0816 ordered_query0068 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0805 (by decide +kernel) ))
    scalar030_07)

theorem coefficient_0078_0146 :
    rowColumnCheck integerGrams directData pair0078 146 = true :=
  row_decoded_column integerGrams directData pair0078 pair0146 146 pair_query0146.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0078 pair0146 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0078 pair0146 1 12 2 15 0 0 0 0 0 pair_query0078.permutations pair_query0146.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0078 pair0146 78 146 72 2 1 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0078 pair_query0146 holo_map072 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 2 15
    12 128 1 30 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0069 ordered_query1017 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1213 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 15 2 12 200 2 8 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0082 ordered_query0146 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 2 15 1 200 2 10 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0806 ordered_query1006 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 15 2 1 128 1 3 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0819 ordered_query0135 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0140 (by decide +kernel) )) scalar065_10)

theorem coefficient_0078_0209 :
    rowColumnCheck integerGrams directData pair0078 209 = true :=
  row_decoded_column integerGrams directData pair0078 pair0209 209 pair_query0209.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0078 pair0209 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0078 pair0209 1 12 3 14 0 0 0 0 0 pair_query0078.permutations pair_query0209.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0078 pair0209 78 209 72 2 1 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0078 pair_query0209 holo_map072 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 3 14
    12 136 1 20 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0070 ordered_query0950 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0813 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 14 3 12 192 2 9 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0081 ordered_query0213 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 3 14 1 192 2 10 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0807 ordered_query0939 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 14 3 1 136 1 3 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0818 ordered_query0202 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0150 (by decide +kernel) )) scalar065_10)

theorem coefficient_0078_0267 :
    rowColumnCheck integerGrams directData pair0078 267 = true :=
  row_decoded_column integerGrams directData pair0078 pair0267 267 pair_query0267.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0078 pair0267 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0078 pair0267 1 12 4 9 0 0 0 0 0 pair_query0078.permutations pair_query0267.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0078 pair0267 78 267 72 2 1 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0078 pair_query0267 holo_map072 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 4
    9 12 12 2 1 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0071 ordered_query0615 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0049 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 9 4 12 68 1 1 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0076 ordered_query0280 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0060 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 12 4 9 1 68 1 30 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0808 ordered_query0604 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 9 4 1 12 2 24 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0813 ordered_query0269 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) )) scalar065_10)

theorem coefficient_0078_0328 :
    rowColumnCheck integerGrams directData pair0078 328 = true :=
  row_decoded_column integerGrams directData pair0078 pair0328 328 pair_query0328.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0078 pair0328 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0078 pair0328 1 12 5 8 0 0 0 0 0 pair_query0078.permutations pair_query0328.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0078 pair0328 78 328 72 2 1 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0078 pair_query0328 holo_map072 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 5
    8 12 4 1 1 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0072 ordered_query0548 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0060 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 8 5 12 76 2 1 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0075 ordered_query0347 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0049 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 12 5 8 1 76 2 24 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0809 ordered_query0537 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0682 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 8 5 1 4 1 30 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0812 ordered_query0336 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1211 (by decide +kernel) )) scalar065_10)

theorem coefficient_0078_0392 :
    rowColumnCheck integerGrams directData pair0078 392 = true :=
  row_decoded_column integerGrams directData pair0078 pair0392 392 pair_query0392.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0078 pair0392 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0078 pair0392 1 12 6 11 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0078.permutations
    pair_query0392.permutations (row_hnum_of_cached_queries integerGrams directData pair0078 pair0392 78 392 72 2 1 13 14 1 (-1) (-48757056057902854962638029692) 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0078
    pair_query0392 holo_map072 holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 6 11 12 132 2 9 21 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0073 ordered_query0749 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    11 6 12 204 2 8 21 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0078 ordered_query0414 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 6 11 1 204 2 24 19 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0810 ordered_query0738 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    11 6 1 132 2 24 18 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0815 ordered_query0403 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0690 (by decide +kernel) )) scalar056_12)

theorem coefficient_0078_0451 :
    rowColumnCheck integerGrams directData pair0078 451 = true :=
  row_decoded_column integerGrams directData pair0078 pair0451 451 pair_query0451.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0078 pair0451 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0078
    pair0451 1 12 7 10 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0078.permutations pair_query0451.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0078 pair0451 78 451 72 2 1 12 14 1 (-1) 48757056057902854962638029692 (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0078 pair_query0451 holo_map072
    holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 7 10 12 140 2 8 21 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0074 ordered_query0682 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 10 7 12 196 2 9 21 28 (-1)
    (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0077 ordered_query0481 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0273
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 7 10 1 196 2 24 18 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0811 ordered_query0671
    mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 10 7 1 140 2 24 19 28 1 (-1) (-36054716399599463140659507423)
    36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0814 ordered_query0470 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691 (by decide +kernel) )) scalar056_00)

theorem coefficient_0078_1008 :
    rowColumnCheck integerGrams directData pair0078 1008 = true :=
  row_decoded_column integerGrams directData pair0078 pair1008 1008 pair_query1008.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0078 pair1008 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0078 pair1008 1 12 17 22 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0078.permutations
    pair_query1008.permutations (row_hnum_of_cached_queries integerGrams directData pair0078 pair1008 78 1008 72 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0078
    pair_query1008 holo_map072 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 17 22 12 2 1 1 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0084 ordered_query1486 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0056 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 22 17 12 74 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0089 ordered_query1151 mixed_map074 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 17 22 1 74 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0821 ordered_query1475 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    22 17 1 2 1 6 11 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0826 ordered_query1140 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0251 (by decide +kernel) )) scalar063_03)

theorem coefficient_0078_1337 :
    rowColumnCheck integerGrams directData pair0078 1337 = true :=
  row_decoded_column integerGrams directData pair0078 pair1337 1337 pair_query1337.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0078 pair1337 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0078 pair1337 1 12 24 29 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0078.permutations
    pair_query1337.permutations (row_hnum_of_cached_queries integerGrams directData pair0078 pair1337 78 1337 72 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0078
    pair_query1337 holo_map072 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 24 29 12 34 1 1 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0091 ordered_query1955 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0056 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 29 24 12 106 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0096 ordered_query1620 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 24 29 1 106 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0828 ordered_query1944 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    29 24 1 34 1 6 11 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0833 ordered_query1609 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0251 (by decide +kernel) )) scalar063_03)

theorem coefficient_0078_1617 :
    rowColumnCheck integerGrams directData pair0078 1617 = true :=
  row_decoded_column integerGrams directData pair0078 pair1617 1617 pair_query1617.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0078 pair1617 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0078 pair1617 1 12 31 36 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0078.permutations
    pair_query1617.permutations (row_hnum_of_cached_queries integerGrams directData pair0078 pair1617 78 1617 72 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0078
    pair_query1617 holo_map072 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 31 36 12 32 1 1 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0098 ordered_query2424 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0056 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 36 31 12 104 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0103 ordered_query2089 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 31 36 1 104 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0835 ordered_query2413 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    36 31 1 32 1 6 11 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0840 ordered_query2078 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0251 (by decide +kernel) )) scalar063_03)

theorem coefficient_0078_1848 :
    rowColumnCheck integerGrams directData pair0078 1848 = true :=
  row_decoded_column integerGrams directData pair0078 pair1848 1848 pair_query1848.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0078 pair1848 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0078 pair1848 1 12 38 43 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0078.permutations
    pair_query1848.permutations (row_hnum_of_cached_queries integerGrams directData pair0078 pair1848 78 1848 72 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0078
    pair_query1848 holo_map072 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 38 43 12 1 1 1 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0105 ordered_query2893 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0056 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 43 38 12 73 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0110 ordered_query2558 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 38 43 1 73 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0842 ordered_query2882 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    43 38 1 1 1 6 11 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0847 ordered_query2547 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0251 (by decide +kernel) )) scalar063_03)

theorem coefficient_0078_2093 :
    rowColumnCheck integerGrams directData pair0078 2093 = true :=
  row_decoded_column integerGrams directData pair0078 pair2093 2093 pair_query2093.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0078 pair2093 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0078 pair2093 1 12 48 53 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0078.permutations
    pair_query2093.permutations (row_hnum_of_cached_queries integerGrams directData pair0078 pair2093 78 2093 72 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0078
    pair_query2093 holo_map072 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 48 53 12 17 1 1 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0115 ordered_query3563 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0056 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 53 48 12 89 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0120 ordered_query3228 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 48 53 1 89 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0852 ordered_query3552 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    53 48 1 17 1 6 11 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0857 ordered_query3217 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0251 (by decide +kernel) )) scalar063_03)

theorem coefficient_0078_2238 :
    rowColumnCheck integerGrams directData pair0078 2238 = true :=
  row_decoded_column integerGrams directData pair0078 pair2238 2238 pair_query2238.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0078 pair2238 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0078 pair2238 1 12 58 63 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0078.permutations
    pair_query2238.permutations (row_hnum_of_cached_queries integerGrams directData pair0078 pair2238 78 2238 72 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0078
    pair_query2238 holo_map072 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 58 63 12 16 1 1 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0125 ordered_query4233 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0056 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 63 58 12 88 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0130 ordered_query3898 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 58 63 1 88 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0862 ordered_query4222 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    63 58 1 16 1 6 11 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0867 ordered_query3887 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0251 (by decide +kernel) )) scalar063_03)

theorem coefficient_0079_0012 :
    rowColumnCheck integerGrams directData pair0079 12 = true :=
  row_decoded_column integerGrams directData pair0079 pair0012 12 pair_query0012.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0079 pair0012 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0079 pair0012 1 13 0 12 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0079.permutations
    pair_query0012.permutations (row_hnum_of_cached_queries integerGrams directData pair0079 pair0012 79 12 64 1 1 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0079
    pair_query0012 holo_map064 holo_dim1 holo_nums1 entry_holo1_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 0 12 13 8 1 10 3 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0067 ordered_query0817 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0403 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    12 0 13 72 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0079 ordered_query0013 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 0 12 1 72 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0871
    ordered_query0805 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 12 0 1 8 1 13 0 40 1 1
    (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query0883 ordered_query0001 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0520
    (by decide +kernel) )) scalar057_05)

theorem coefficient_0079_0079 :
    rowColumnCheck integerGrams directData pair0079 79 = true :=
  row_decoded_column integerGrams directData pair0079 pair0079 79 pair_query0079.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0079 pair0079 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0079 pair0079 1 13 1 13 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0079.permutations
    pair_query0079.permutations (row_hnum_of_cached_queries integerGrams directData pair0079 pair0079 79 79 64 1 1 1 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0079
    pair_query0079 holo_map064 holo_dim1 holo_nums1 entry_holo1_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 13 13 0 0 1 13 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0068 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0080 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 13 1 13 64 1 1 1 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0080 ordered_query0080 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 1 13 1 64 1 11 11 40 1 1 61196694236783576917137692000 61196694236783576917137692000
    IntegerQuarticData.mixed1 ordered_query0872 ordered_query0872 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0451 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    13 1 1 0 0 13 1 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query0884 ordered_query0068 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0872 (by decide +kernel) )) scalar057_06)

theorem coefficient_0079_0145 :
    rowColumnCheck integerGrams directData pair0079 145 = true :=
  row_decoded_column integerGrams directData pair0079 pair0145 145 pair_query0145.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0079 pair0145 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0079 pair0145 1 13 2 14 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0079.permutations
    pair_query0145.permutations (row_hnum_of_cached_queries integerGrams directData pair0079 pair0145 79 145 64 1 1 2 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0079
    pair_query0145 holo_map064 holo_dim1 holo_nums1 entry_holo1_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 2 14 13 128 1 30 23 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0069 ordered_query0951 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1223 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 14 2 13 192 2 9 8 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0081 ordered_query0147 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 2 14 1 192 2 19 18 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query0873 ordered_query0939 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0550 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 14 2 1 128 1 33 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0885 ordered_query0135 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1340 (by decide +kernel) )) scalar057_01)

theorem coefficient_0079_0210 :
    rowColumnCheck integerGrams directData pair0079 210 = true :=
  row_decoded_column integerGrams directData pair0079 pair0210 210 pair_query0210.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0079 pair0210 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0079 pair0210 1 13 3 15 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0079.permutations
    pair_query0210.permutations (row_hnum_of_cached_queries integerGrams directData pair0079 pair0210 79 210 64 1 1 3 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0079
    pair_query0210 holo_map064 holo_dim1 holo_nums1 entry_holo1_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 3 15 13 136 1 20 33 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0070 ordered_query1018 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0833 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 15 3 13 200 2 8 9 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0082 ordered_query0214 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 3 15 1 200 2 18 19 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query0874 ordered_query1006 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 15 3 1 136 1 23 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0886 ordered_query0202 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0950 (by decide +kernel) )) scalar057_01)

theorem coefficient_0079_0266 :
    rowColumnCheck integerGrams directData pair0079 266 = true :=
  row_decoded_column integerGrams directData pair0079 pair0266 266 pair_query0266.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0079 pair0266 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0079 pair0266 1 13 4 8 0 0 0 0 0 pair_query0079.permutations pair_query0266.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0079 pair0266 79 266 64 1 1 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0079 pair_query0266 holo_map064 holo_dim1 holo_nums1 entry_holo1_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 4
    8 13 12 2 1 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0071 ordered_query0549 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0048 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 8 4 13 76 2 1 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0075 ordered_query0281 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0048 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 13 4 8 1 76 2 25 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0875 ordered_query0537 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0710 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 8 4 1 12 2 25 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0879 ordered_query0269 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) )) scalar065_10)

theorem coefficient_0079_0329 :
    rowColumnCheck integerGrams directData pair0079 329 = true :=
  row_decoded_column integerGrams directData pair0079 pair0329 329 pair_query0329.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0079 pair0329 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0079 pair0329 1 13 5 9 0 0 0 0 0 pair_query0079.permutations pair_query0329.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0079 pair0329 79 329 64 1 1 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0079 pair_query0329 holo_map064 holo_dim1 holo_nums1 entry_holo1_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 5
    9 13 4 1 1 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0072 ordered_query0616 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0061 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 9 5 13 68 1 1 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0076 ordered_query0348 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0061 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 13 5 9 1 68 1 31 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0876 ordered_query0604 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9 5 1 4 1 31 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0880 ordered_query0336 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1251 (by decide +kernel) )) scalar065_10)

theorem coefficient_0079_0391 :
    rowColumnCheck integerGrams directData pair0079 391 = true :=
  row_decoded_column integerGrams directData pair0079 pair0391 391 pair_query0391.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0079 pair0391 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0079 pair0391 1 13 6 10 0 0 0 0 0 pair_query0079.permutations pair_query0391.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0079 pair0391 79 391 64 1 1 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0079 pair_query0391 holo_map064 holo_dim1 holo_nums1 entry_holo1_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 6
    10 13 132 2 9 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0073 ordered_query0683 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0274 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 10 6 13 196 2 9 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0077 ordered_query0415 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 6 10 1 196 2 27 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0877 ordered_query0671 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 10 6 1 132 2 27 18 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0881 ordered_query0403
    mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) )) scalar065_10)

theorem coefficient_0079_0452 :
    rowColumnCheck integerGrams directData pair0079 452 = true :=
  row_decoded_column integerGrams directData pair0079 pair0452 452 pair_query0452.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0079 pair0452 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0079 pair0452 1 13 7 11 0 0 0 0 0 pair_query0079.permutations pair_query0452.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0079 pair0452 79 452 64 1 1 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0079 pair_query0452 holo_map064 holo_dim1 holo_nums1 entry_holo1_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 7
    11 13 140 2 8 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0074 ordered_query0750 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0247 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 11 7 13 204 2 8 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0078 ordered_query0482 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 7 11 1 204 2 26 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0878 ordered_query0738 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 11 7 1 140 2 26 19 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0882 ordered_query0470
    mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) )) scalar065_10)

theorem coefficient_0079_0958 :
    rowColumnCheck integerGrams directData pair0079 958 = true :=
  row_decoded_column integerGrams directData pair0079 pair0958 958 pair_query0958.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0079 pair0958 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0079
    pair0958 1 13 16 22 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0079.permutations pair_query0958.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0079 pair0958 79 958 64 1 1 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0079 pair_query0958 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 16 22 13 10 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0083 ordered_query1487 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 22 16 13 74 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0089 ordered_query1085 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 13 16 22 1 74 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0887 ordered_query1475 mixed_map074
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 22 16 1 10 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0893 ordered_query1073 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0079_1151 :
    rowColumnCheck integerGrams directData pair0079 1151 = true :=
  row_decoded_column integerGrams directData pair0079 pair1151 1151 pair_query1151.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0079 pair1151 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0079 pair1151 1 13 20 21 0 0 0 0 0 pair_query0079.permutations pair_query1151.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0079 pair1151 79 1151 64 1 1 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0079 pair_query1151 holo_map064 holo_dim1 holo_nums1 entry_holo1_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    20 21 13 14 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0087 ordered_query1420 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 21 20 13 78 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0088 ordered_query1353 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 20 21 1 78 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0891 ordered_query1408 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 21 20 1 14 3 6 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0892 ordered_query1341 mixed_map014
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0079_1294 :
    rowColumnCheck integerGrams directData pair0079 1294 = true :=
  row_decoded_column integerGrams directData pair0079 pair1294 1294 pair_query1294.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0079 pair1294 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0079
    pair1294 1 13 23 29 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0079.permutations pair_query1294.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0079 pair1294 79 1294 64 1 1 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0079 pair_query1294 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 23 29 13 42 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0090 ordered_query1956 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 29 23 13 106 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0096 ordered_query1554 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 13 23 29 1 106 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0894 ordered_query1944 mixed_map106
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 29 23 1 42 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0900 ordered_query1542 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0079_1459 :
    rowColumnCheck integerGrams directData pair0079 1459 = true :=
  row_decoded_column integerGrams directData pair0079 pair1459 1459 pair_query1459.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0079 pair1459 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0079 pair1459 1 13 27 28 0 0 0 0 0 pair_query0079.permutations pair_query1459.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0079 pair1459 79 1459 64 1 1 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0079 pair_query1459 holo_map064 holo_dim1 holo_nums1 entry_holo1_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    27 28 13 46 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0094 ordered_query1889 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 28 27 13 110 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0095 ordered_query1822 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 27 28 1 110 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0898 ordered_query1877 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 28 27 1 46 3 6 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0899 ordered_query1810 mixed_map046
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0079_1581 :
    rowColumnCheck integerGrams directData pair0079 1581 = true :=
  row_decoded_column integerGrams directData pair0079 pair1581 1581 pair_query1581.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0079 pair1581 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0079
    pair1581 1 13 30 36 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0079.permutations pair_query1581.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0079 pair1581 79 1581 64 1 1 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0079 pair_query1581 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 30 36 13 40 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0097 ordered_query2425 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 36
    30 13 104 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0103 ordered_query2023 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 30 36 1 104 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0901
    ordered_query2413 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 36 30 1 40 2 4 10 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0907 ordered_query2011 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0079_1718 :
    rowColumnCheck integerGrams directData pair0079 1718 = true :=
  row_decoded_column integerGrams directData pair0079 pair1718 1718 pair_query1718.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0079 pair1718 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0079 pair1718 1 13 34 35 0 0 0 0 0 pair_query0079.permutations pair_query1718.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0079 pair1718 79 1718 64 1 1 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0079 pair_query1718 holo_map064 holo_dim1 holo_nums1 entry_holo1_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    34 35 13 44 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0101 ordered_query2358 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 35 34 13 108 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0102 ordered_query2291 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 34 35 1 108 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0905 ordered_query2346 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 35 34 1 44 3 6 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0906 ordered_query2279 mixed_map044
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0079_1819 :
    rowColumnCheck integerGrams directData pair0079 1819 = true :=
  row_decoded_column integerGrams directData pair0079 pair1819 1819 pair_query1819.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0079 pair1819 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0079
    pair1819 1 13 37 43 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0079.permutations pair_query1819.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0079 pair1819 79 1819 64 1 1 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0079 pair_query1819 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 37 43 13 9 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0104 ordered_query2894 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 43 37 13 73 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0110 ordered_query2492 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 13 37 43 1 73 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0908 ordered_query2882 mixed_map073
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 43 37 1 9 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0914 ordered_query2480 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0079_1928 :
    rowColumnCheck integerGrams directData pair0079 1928 = true :=
  row_decoded_column integerGrams directData pair0079 pair1928 1928 pair_query1928.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0079 pair1928 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0079 pair1928 1 13 41 42 0 0 0 0 0 pair_query0079.permutations pair_query1928.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0079 pair1928 79 1928 64 1 1 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0079 pair_query1928 holo_map064 holo_dim1 holo_nums1 entry_holo1_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    41 42 13 13 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0108 ordered_query2827 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 42 41 13 77 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0109 ordered_query2760 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 41 42 1 77 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0912 ordered_query2815 mixed_map077 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 42 41 1 13 3 6 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0913 ordered_query2748 mixed_map013
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0079_2074 :
    rowColumnCheck integerGrams directData pair0079 2074 = true :=
  row_decoded_column integerGrams directData pair0079 pair2074 2074 pair_query2074.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0079 pair2074 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0079
    pair2074 1 13 47 53 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0079.permutations pair_query2074.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0079 pair2074 79 2074 64 1 1 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0079 pair_query2074 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 47 53 13 25 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0114 ordered_query3564 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 53 47 13 89 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0120 ordered_query3162 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 13 47 53 1 89 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0918 ordered_query3552 mixed_map089
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 53 47 1 25 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0924 ordered_query3150 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0079_2143 :
    rowColumnCheck integerGrams directData pair0079 2143 = true :=
  row_decoded_column integerGrams directData pair0079 pair2143 2143 pair_query2143.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0079 pair2143 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0079 pair2143 1 13 51 52 0 0 0 0 0 pair_query0079.permutations pair_query2143.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0079 pair2143 79 2143 64 1 1 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0079 pair_query2143 holo_map064 holo_dim1 holo_nums1 entry_holo1_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    51 52 13 29 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0118 ordered_query3497 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 52 51 13 93 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0119 ordered_query3430 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 51 52 1 93 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0922 ordered_query3485 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 52 51 1 29 3 6 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0923 ordered_query3418 mixed_map029
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0079_2229 :
    rowColumnCheck integerGrams directData pair0079 2229 = true :=
  row_decoded_column integerGrams directData pair0079 pair2229 2229 pair_query2229.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0079 pair2229 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0079
    pair2229 1 13 57 63 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0079.permutations pair_query2229.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0079 pair2229 79 2229 64 1 1 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0079 pair_query2229 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 57 63 13 24 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0124 ordered_query4234 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 63
    57 13 88 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0130 ordered_query3832 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 57 63 1 88 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0928
    ordered_query4222 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 63 57 1 24 2 4 10 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0934 ordered_query3820 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0079_2258 :
    rowColumnCheck integerGrams directData pair0079 2258 = true :=
  row_decoded_column integerGrams directData pair0079 pair2258 2258 pair_query2258.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0079 pair2258 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0079 pair2258 1 13 61 62 0 0 0 0 0 pair_query0079.permutations pair_query2258.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0079 pair2258 79 2258 64 1 1 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0079 pair_query2258 holo_map064 holo_dim1 holo_nums1 entry_holo1_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    61 62 13 28 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0128 ordered_query4167 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 62 61 13 92 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0129 ordered_query4100 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 61 62 1 92 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0932 ordered_query4155 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 62 61 1 28 3 6 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0933 ordered_query4088 mixed_map028
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0080_0015 :
    rowColumnCheck integerGrams directData pair0080 15 = true :=
  row_decoded_column integerGrams directData pair0080 pair0015 15 pair_query0015.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0080 pair0015 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0080 pair0015 1 14 0 15 0 0 0 0 0 pair_query0080.permutations pair_query0015.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0080 pair0015 80 15 192 2 9 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0080 pair_query0015 holo_map192 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 0
    15 14 8 1 10 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0067 ordered_query1019 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0433 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 15 0 14 200 2 8 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0082 ordered_query0014 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0224
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 0 15 1 200 2 17 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0938 ordered_query1006 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 15 0 1 8 1 23 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0953 ordered_query0001 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0920 (by decide +kernel) )) scalar065_10)

theorem coefficient_0080_0080 :
    rowColumnCheck integerGrams directData pair0080 80 = true :=
  row_decoded_column integerGrams directData pair0080 pair0080 80 pair_query0080.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0080 pair0080 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0080 pair0080 1 14 1 14 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0080.permutations
    pair_query0080.permutations (row_hnum_of_cached_queries integerGrams directData pair0080 pair0080 80 80 192 2 9 9 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0080
    pair_query0080 holo_map192 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 14 14 0 0 1 14 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0068 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0081 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 14 1 14 192 2 9 9 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0081 ordered_query0081 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 1 14 1 192 2 18 18 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query0939 ordered_query0939 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    14 1 1 0 0 14 1 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query0952 ordered_query0068 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0939 (by decide +kernel) )) scalar047_03)

theorem coefficient_0080_0144 :
    rowColumnCheck integerGrams directData pair0080 144 = true :=
  row_decoded_column integerGrams directData pair0080 pair0144 144 pair_query0144.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0080 pair0144 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0080 pair0144 1 14 2 13 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0080.permutations
    pair_query0144.permutations (row_hnum_of_cached_queries integerGrams directData pair0080 pair0144 80 144 192 2 9 8 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0080 pair_query0144 holo_map192 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 2 13 14 128 1 30 33 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0069 ordered_query0885 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1233 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 13 2 14 64 1 1 2 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0080 ordered_query0148 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 2 13 1 64 1 12 11 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query0940 ordered_query0872 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0491 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 13 2 1 128 1 23 20 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0951 ordered_query0135 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0940 (by decide +kernel) )) scalar030_02)

theorem coefficient_0080_0207 :
    rowColumnCheck integerGrams directData pair0080 207 = true :=
  row_decoded_column integerGrams directData pair0080 pair0207 207 pair_query0207.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0080 pair0207 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0080 pair0207 1 14 3 12 0 0 0 0 0 pair_query0080.permutations pair_query0207.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0080 pair0207 80 207 192 2 9 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0080 pair_query0207 holo_map192 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 3
    12 14 136 1 20 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0070 ordered_query0818 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0803 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 12 3 14 72 2 1 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0079 ordered_query0215 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 3 12 1 72 2 18 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0941 ordered_query0805 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 12 3 1 136 1 13 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0950 ordered_query0202 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0550 (by decide +kernel) )) scalar065_10)

theorem coefficient_0080_0269 :
    rowColumnCheck integerGrams directData pair0080 269 = true :=
  row_decoded_column integerGrams directData pair0080 pair0269 269 pair_query0269.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0080 pair0269 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0080
    pair0269 1 14 4 11 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0080.permutations pair_query0269.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0080 pair0269 80 269 192 2 9 11 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0080 pair_query0269
    holo_map192 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 4 11 14 12 2 1 23 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0071 ordered_query0751 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 11 4 14 204 2 8 20 28 (-1)
    (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0078 ordered_query0282 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0244
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 4 11 1 204 2 25 19 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query0942 ordered_query0738
    mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 11 4 1 12 2 26 10 28 1 1 8754044484232528676503037730
    8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0949 ordered_query0269 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738 (by decide +kernel) )) scalar047_01)

theorem coefficient_0080_0330 :
    rowColumnCheck integerGrams directData pair0080 330 = true :=
  row_decoded_column integerGrams directData pair0080 pair0330 330 pair_query0330.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0080 pair0330 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0080 pair0330 1 14 5 10 0 0 0 0 0 pair_query0080.permutations pair_query0330.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0080 pair0330 80 330 192 2 9 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0080 pair_query0330 holo_map192 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 5
    10 14 4 1 1 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0072 ordered_query0684 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0062 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 10 5 14 196 2 9 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0077 ordered_query0349 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0275
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 5 10 1 196 2 26 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0943 ordered_query0671 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 10 5 1 4 1 32 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0948 ordered_query0336 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1291 (by decide +kernel) )) scalar065_10)

theorem coefficient_0080_0390 :
    rowColumnCheck integerGrams directData pair0080 390 = true :=
  row_decoded_column integerGrams directData pair0080 pair0390 390 pair_query0390.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0080 pair0390 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0080 pair0390 1 14 6 9 0 0 0 0 0 pair_query0080.permutations pair_query0390.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0080 pair0390 80 390 192 2 9 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0080 pair_query0390 holo_map192 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 6
    9 14 132 2 9 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0073 ordered_query0617 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0275 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 9 6 14 68 1 1 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0076 ordered_query0416 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 6 9 1 68 1 32 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0944 ordered_query0604 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 9 6 1 132 2 26 18 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0947 ordered_query0403
    mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) )) scalar065_10)

theorem coefficient_0080_0449 :
    rowColumnCheck integerGrams directData pair0080 449 = true :=
  row_decoded_column integerGrams directData pair0080 pair0449 449 pair_query0449.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0080 pair0449 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0080 pair0449 1 14 7 8 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0080.permutations
    pair_query0449.permutations (row_hnum_of_cached_queries integerGrams directData pair0080 pair0449 80 449 192 2 9 10 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0080
    pair_query0449 holo_map192 holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 7 8 14 140 2 8 20 28 (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165)
    IntegerQuarticData.mixed2 ordered_query0074 ordered_query0550 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    8 7 14 76 2 1 23 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0075 ordered_query0483 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 7 8 1 76 2 26 10 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0945
    ordered_query0537 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 8 7 1 140 2 25 19 28 1 (-1)
    34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query0946 ordered_query0470 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719
    (by decide +kernel) )) scalar030_00)

theorem coefficient_0080_1105 :
    rowColumnCheck integerGrams directData pair0080 1105 = true :=
  row_decoded_column integerGrams directData pair0080 pair1105 1105 pair_query1105.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0080 pair1105 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0080 pair1105 1 14 19 22 0 0 0 0 0 pair_query0080.permutations pair_query1105.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0080 pair1105 80 1105 192 2 9 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0080 pair_query1105 holo_map192 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    19 22 14 138 2 8 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0086 ordered_query1488 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0237 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 22 19 14 74 3 0 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0089 ordered_query1287 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 19 22 1 74 3 3 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0957 ordered_query1475 mixed_map074 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 22 19 1 138 2 4 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0960 ordered_query1274 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0080_1420 :
    rowColumnCheck integerGrams directData pair0080 1420 = true :=
  row_decoded_column integerGrams directData pair0080 pair1420 1420 pair_query1420.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0080 pair1420 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0080 pair1420 1 14 26 29 0 0 0 0 0 pair_query0080.permutations pair_query1420.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0080 pair1420 80 1420 192 2 9 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0080 pair_query1420 holo_map192 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    26 29 14 170 2 8 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0093 ordered_query1957 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0237 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 29 26 14 106 3 0 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0096 ordered_query1756 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 26 29 1 106 3 3 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0964 ordered_query1944 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 29 26 1 170 2 4 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0967 ordered_query1743 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0080_1686 :
    rowColumnCheck integerGrams directData pair0080 1686 = true :=
  row_decoded_column integerGrams directData pair0080 pair1686 1686 pair_query1686.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0080 pair1686 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0080 pair1686 1 14 33 36 0 0 0 0 0 pair_query0080.permutations pair_query1686.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0080 pair1686 80 1686 192 2 9 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0080 pair_query1686 holo_map192 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    33 36 14 168 2 8 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0100 ordered_query2426 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0237 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 1 36 33 14 104 3 0 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0103 ordered_query2225 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 33 36 1 104 3 3 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0971 ordered_query2413 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 36 33 1 168 2 4 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0974 ordered_query2212
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0080_1903 :
    rowColumnCheck integerGrams directData pair0080 1903 = true :=
  row_decoded_column integerGrams directData pair0080 pair1903 1903 pair_query1903.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0080 pair1903 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0080 pair1903 1 14 40 43 0 0 0 0 0 pair_query0080.permutations pair_query1903.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0080 pair1903 80 1903 192 2 9 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0080 pair_query1903 holo_map192 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    40 43 14 137 2 8 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0107 ordered_query2895 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0237 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 43 40 14 73 3 0 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0110 ordered_query2694 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 40 43 1 73 3 3 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0978 ordered_query2882 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 43 40 1 137 2 4 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0981 ordered_query2681 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0080_2128 :
    rowColumnCheck integerGrams directData pair0080 2128 = true :=
  row_decoded_column integerGrams directData pair0080 pair2128 2128 pair_query2128.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0080 pair2128 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0080 pair2128 1 14 50 53 0 0 0 0 0 pair_query0080.permutations pair_query2128.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0080 pair2128 80 2128 192 2 9 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0080 pair_query2128 holo_map192 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    50 53 14 153 2 8 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0117 ordered_query3565 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0237 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 53 50 14 89 3 0 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0120 ordered_query3364 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 50 53 1 89 3 3 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0988 ordered_query3552 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 53 50 1 153 2 4 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0991 ordered_query3351 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0080_2253 :
    rowColumnCheck integerGrams directData pair0080 2253 = true :=
  row_decoded_column integerGrams directData pair0080 pair2253 2253 pair_query2253.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0080 pair2253 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0080 pair2253 1 14 60 63 0 0 0 0 0 pair_query0080.permutations pair_query2253.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0080 pair2253 80 2253 192 2 9 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0080 pair_query2253 holo_map192 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    60 63 14 152 2 8 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0127 ordered_query4235 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0237 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 1 63 60 14 88 3 0 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0130 ordered_query4034 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 60 63 1 88 3 3 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0998 ordered_query4222 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 63 60 1 152 2 4 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1001 ordered_query4021
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0081_0014 :
    rowColumnCheck integerGrams directData pair0081 14 = true :=
  row_decoded_column integerGrams directData pair0081 pair0014 14 pair_query0014.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0081 pair0014 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0081 pair0014 1 15 0 14 0 0 0 0 0 pair_query0081.permutations pair_query0014.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0081 pair0014 81 14 200 2 8 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0081 pair_query0014 holo_map200 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 0
    14 15 8 1 10 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0067 ordered_query0953 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0423 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 14 0 15 192 2 9 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0081 ordered_query0015 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0252
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 0 14 1 192 2 17 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1005 ordered_query0939 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 14 0 1 8 1 33 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1019 ordered_query0001 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1320 (by decide +kernel) )) scalar065_10)

theorem coefficient_0081_0081 :
    rowColumnCheck integerGrams directData pair0081 81 = true :=
  row_decoded_column integerGrams directData pair0081 pair0081 81 pair_query0081.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0081 pair0081 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0081 pair0081 1 15 1 15 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0081.permutations
    pair_query0081.permutations (row_hnum_of_cached_queries integerGrams directData pair0081 pair0081 81 81 200 2 8 8 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0081
    pair_query0081 holo_map200 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 15 15 0 0 1 15 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0068 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0082 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 15 1 15 200 2 8 8 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0082 ordered_query0082 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 1 15 1 200 2 19 19 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query1006 ordered_query1006 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    15 1 1 0 0 15 1 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query1020 ordered_query0068 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1006 (by decide +kernel) )) scalar047_03)

theorem coefficient_0081_0143 :
    rowColumnCheck integerGrams directData pair0081 143 = true :=
  row_decoded_column integerGrams directData pair0081 pair0143 143 pair_query0143.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0081 pair0143 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0081 pair0143 1 15 2 12 0 0 0 0 0 pair_query0081.permutations pair_query0143.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0081 pair0143 81 143 200 2 8 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0081 pair_query0143 holo_map200 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 2
    12 15 128 1 30 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0069 ordered_query0819 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1203 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 12 2 15 72 2 1 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0079 ordered_query0149 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 2 12 1 72 2 19 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1007 ordered_query0805 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12 2 1 128 1 13 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1017 ordered_query0135 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0540 (by decide +kernel) )) scalar065_10)

theorem coefficient_0081_0208 :
    rowColumnCheck integerGrams directData pair0081 208 = true :=
  row_decoded_column integerGrams directData pair0081 pair0208 208 pair_query0208.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0081 pair0208 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0081 pair0208 1 15 3 13 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0081.permutations
    pair_query0208.permutations (row_hnum_of_cached_queries integerGrams directData pair0081 pair0208 81 208 200 2 8 9 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0081 pair_query0208 holo_map200 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 3 13 15 136 1 20 23 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0070 ordered_query0886 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0823 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 13 3 15 64 1 1 3 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0080 ordered_query0216 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3 13 1 64 1 13 11 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query1008 ordered_query0872 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0531 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 13 3 1 136 1 33 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1018 ordered_query0202 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1350 (by decide +kernel) )) scalar030_02)

theorem coefficient_0081_0268 :
    rowColumnCheck integerGrams directData pair0081 268 = true :=
  row_decoded_column integerGrams directData pair0081 pair0268 268 pair_query0268.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0081 pair0268 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0081 pair0268 1 15 4 10 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0081.permutations
    pair_query0268.permutations (row_hnum_of_cached_queries integerGrams directData pair0081 pair0268 81 268 200 2 8 11 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0081
    pair_query0268 holo_map200 holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 4 10 15 12 2 1 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0071 ordered_query0685 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    10 4 15 196 2 9 20 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0077 ordered_query0283 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 4 10 1 196 2 25 18 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query1009 ordered_query0671 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    10 4 1 12 2 27 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query1015 ordered_query0269 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0766 (by decide +kernel) )) scalar047_00)

theorem coefficient_0081_0331 :
    rowColumnCheck integerGrams directData pair0081 331 = true :=
  row_decoded_column integerGrams directData pair0081 pair0331 331 pair_query0331.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0081 pair0331 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0081 pair0331 1 15 5 11 0 0 0 0 0 pair_query0081.permutations pair_query0331.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0081 pair0331 81 331 200 2 8 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0081 pair_query0331 holo_map200 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 5
    11 15 4 1 1 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0072 ordered_query0752 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0063 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 11 5 15 204 2 8 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0078 ordered_query0350 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0246
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 5 11 1 204 2 27 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1010 ordered_query0738 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 11 5 1 4 1 33 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1016 ordered_query0336 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1331 (by decide +kernel) )) scalar065_10)

theorem coefficient_0081_0389 :
    rowColumnCheck integerGrams directData pair0081 389 = true :=
  row_decoded_column integerGrams directData pair0081 pair0389 389 pair_query0389.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0081 pair0389 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0081
    pair0389 1 15 6 8 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0081.permutations pair_query0389.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0081 pair0389 81 389 200 2 8 10 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0081 pair_query0389
    holo_map200 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 6 8 15 132 2 9 20 28 (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165
    IntegerQuarticData.mixed2 ordered_query0073 ordered_query0551 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    8 6 15 76 2 1 22 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0075 ordered_query0417 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 6 8 1 76 2 27 10 28 (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query1011
    ordered_query0537 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0766 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 8 6 1 132 2 25 18 28 1 (-1)
    (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query1013 ordered_query0403 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718
    (by decide +kernel) )) scalar030_01)

theorem coefficient_0081_0450 :
    rowColumnCheck integerGrams directData pair0081 450 = true :=
  row_decoded_column integerGrams directData pair0081 pair0450 450 pair_query0450.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0081 pair0450 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0081 pair0450 1 15 7 9 0 0 0 0 0 pair_query0081.permutations pair_query0450.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0081 pair0450 81 450 200 2 8 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0081 pair_query0450 holo_map200 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 7
    9 15 140 2 8 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0074 ordered_query0618 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 9 7 15 68 1 1 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0076 ordered_query0484 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7 9 1 68 1 33 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1012 ordered_query0604 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1331 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 9 7 1 140 2 27 19 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1014 ordered_query0470
    mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) )) scalar065_10)

theorem coefficient_0081_1057 :
    rowColumnCheck integerGrams directData pair0081 1057 = true :=
  row_decoded_column integerGrams directData pair0081 pair1057 1057 pair_query1057.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0081 pair1057 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0081 pair1057 1 15 18 22 0 0 0 0 0 pair_query0081.permutations pair_query1057.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0081 pair1057 81 1057 200 2 8 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0081 pair_query1057 holo_map200 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    18 22 15 130 2 9 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0085 ordered_query1489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 22 18 15 74 3 0 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0089 ordered_query1221 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 18 22 1 74 3 4 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1023 ordered_query1475 mixed_map074 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 22 18 1 130 2 4 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1027 ordered_query1207 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )) scalar065_10)

theorem coefficient_0081_1379 :
    rowColumnCheck integerGrams directData pair0081 1379 = true :=
  row_decoded_column integerGrams directData pair0081 pair1379 1379 pair_query1379.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0081 pair1379 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0081 pair1379 1 15 25 29 0 0 0 0 0 pair_query0081.permutations pair_query1379.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0081 pair1379 81 1379 200 2 8 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0081 pair_query1379 holo_map200 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    25 29 15 162 2 9 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0092 ordered_query1958 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 29 25 15 106 3 0 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0096 ordered_query1690 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 25 29 1 106 3 4 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1030 ordered_query1944 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 29 25 1 162 2 4 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1034 ordered_query1676 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )) scalar065_10)

theorem coefficient_0081_1652 :
    rowColumnCheck integerGrams directData pair0081 1652 = true :=
  row_decoded_column integerGrams directData pair0081 pair1652 1652 pair_query1652.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0081 pair1652 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0081 pair1652 1 15 32 36 0 0 0 0 0 pair_query0081.permutations pair_query1652.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0081 pair1652 81 1652 200 2 8 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0081 pair_query1652 holo_map200 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    32 36 15 160 2 9 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0099 ordered_query2427 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 1 36 32 15 104 3 0 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0103 ordered_query2159 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 32 36 1 104 3 4 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1037 ordered_query2413 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 36 32 1 160 2 4 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1041 ordered_query2145
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )) scalar065_10)

theorem coefficient_0081_1876 :
    rowColumnCheck integerGrams directData pair0081 1876 = true :=
  row_decoded_column integerGrams directData pair0081 pair1876 1876 pair_query1876.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0081 pair1876 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0081 pair1876 1 15 39 43 0 0 0 0 0 pair_query0081.permutations pair_query1876.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0081 pair1876 81 1876 200 2 8 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0081 pair_query1876 holo_map200 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    39 43 15 129 2 9 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0106 ordered_query2896 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 43 39 15 73 3 0 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0110 ordered_query2628 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 39 43 1 73 3 4 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1044 ordered_query2882 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 43 39 1 129 2 4 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1048 ordered_query2614 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )) scalar065_10)

theorem coefficient_0081_2111 :
    rowColumnCheck integerGrams directData pair0081 2111 = true :=
  row_decoded_column integerGrams directData pair0081 pair2111 2111 pair_query2111.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0081 pair2111 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0081 pair2111 1 15 49 53 0 0 0 0 0 pair_query0081.permutations pair_query2111.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0081 pair2111 81 2111 200 2 8 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0081 pair_query2111 holo_map200 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    49 53 15 145 2 9 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0116 ordered_query3566 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 53 49 15 89 3 0 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0120 ordered_query3298 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 49 53 1 89 3 4 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1054 ordered_query3552 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 53 49 1 145 2 4 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1058 ordered_query3284 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )) scalar065_10)

theorem coefficient_0081_2246 :
    rowColumnCheck integerGrams directData pair0081 2246 = true :=
  row_decoded_column integerGrams directData pair0081 pair2246 2246 pair_query2246.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0081 pair2246 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0081 pair2246 1 15 59 63 0 0 0 0 0 pair_query0081.permutations pair_query2246.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0081 pair2246 81 2246 200 2 8 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0081 pair_query2246 holo_map200 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    59 63 15 144 2 9 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0126 ordered_query4236 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 1 63 59 15 88 3 0 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0130 ordered_query3968 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 59 63 1 88 3 4 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1064 ordered_query4222 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 63 59 1 144 2 4 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1068 ordered_query3954
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )) scalar065_10)

theorem coefficient_0082_0017 :
    rowColumnCheck integerGrams directData pair0082 17 = true :=
  row_decoded_column integerGrams directData pair0082 pair0017 17 pair_query0017.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0082 pair0017 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0082 pair0017 1 16 0 17 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0082.permutations
    pair_query0017.permutations (row_hnum_of_cached_queries integerGrams directData pair0082 pair0017 82 17 10 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0082
    pair_query0017 holo_map010 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 0 17 16 8 1 10 14 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0067 ordered_query1155 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0414 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    17 0 16 2 1 1 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0084 ordered_query0016 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 0 17 1 2 1 10 11 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query1072 ordered_query1140 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0411 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 16 17 0 1 8 1 4 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query1089 ordered_query0001 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0160 (by decide +kernel) )) scalar030_05)

theorem coefficient_0082_0082 :
    rowColumnCheck integerGrams directData pair0082 82 = true :=
  row_decoded_column integerGrams directData pair0082 pair0082 82 pair_query0082.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0082 pair0082 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0082
    pair0082 1 16 1 16 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0082.permutations pair_query0082.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0082 pair0082 82 82 10 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0082 pair_query0082 holo_map010 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 16 16 0 0 1 16 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0068
    ordered_query1088 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 16 1 16 10 2 1 1 28 1
    1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0083 ordered_query0083 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0029
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 1 16 1 10 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query1073 ordered_query1073 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 16 1 1 0 0 16 1 67 1 1 47205546730511225992418442960
    47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query1088 ordered_query0068 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1073 (by decide +kernel) ))
    scalar030_07)

theorem coefficient_0082_0150 :
    rowColumnCheck integerGrams directData pair0082 150 = true :=
  row_decoded_column integerGrams directData pair0082 pair0150 150 pair_query0150.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0082 pair0150 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0082 pair0150 1 16 2 19 0 0 0 0 0 pair_query0082.permutations pair_query0150.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0082 pair0150 82 150 10 2 1 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0082 pair_query0150 holo_map010 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 2 19
    16 128 1 30 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0069 ordered_query1289 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1214 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 19 2 16 138 2 8 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0086 ordered_query0150 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 2 19 1 138 2 10 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1074 ordered_query1274 mixed_map138 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 19 2 1 128 1 4 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1091 ordered_query0135 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0180 (by decide +kernel) )) scalar065_10)

theorem coefficient_0082_0213 :
    rowColumnCheck integerGrams directData pair0082 213 = true :=
  row_decoded_column integerGrams directData pair0082 pair0213 213 pair_query0213.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0082 pair0213 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0082 pair0213 1 16 3 18 0 0 0 0 0 pair_query0082.permutations pair_query0213.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0082 pair0213 82 213 10 2 1 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0082 pair_query0213 holo_map010 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 3 18
    16 136 1 20 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0070 ordered_query1222 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0814 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 18 3 16 130 2 9 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0085 ordered_query0217 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 3 18 1 130 2 10 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1075 ordered_query1207 mixed_map130 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 18 3 1 136 1 4 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1090 ordered_query0202 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0190 (by decide +kernel) )) scalar065_10)

theorem coefficient_0082_0340 :
    rowColumnCheck integerGrams directData pair0082 340 = true :=
  row_decoded_column integerGrams directData pair0082 pair0340 340 pair_query0340.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0082 pair0340 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0082 pair0340 1 16 5 20 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0082.permutations
    pair_query0340.permutations (row_hnum_of_cached_queries integerGrams directData pair0082 pair0340 82 340 10 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0082
    pair_query0340 holo_map010 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 5 20 16 4 1 1 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0072 ordered_query1356 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    20 5 16 14 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0087 ordered_query0351 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 5 20 1 14 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1077
    ordered_query1341 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 20 5 1 4 1 4 11 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1092 ordered_query0336 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0171
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0082_0579 :
    rowColumnCheck integerGrams directData pair0082 579 = true :=
  row_decoded_column integerGrams directData pair0082 pair0579 579 pair_query0579.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0082 pair0579 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0082 pair0579 1 16 9 21 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0082.permutations
    pair_query0579.permutations (row_hnum_of_cached_queries integerGrams directData pair0082 pair0579 82 579 10 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0082
    pair_query0579 holo_map010 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 9 21 16 68 1 1 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0076 ordered_query1423 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    21 9 16 78 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0088 ordered_query0619 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 9 21 1 78 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1081
    ordered_query1408 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 21 9 1 68 1 4 11 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1093 ordered_query0604 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0171
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0082_0802 :
    rowColumnCheck integerGrams directData pair0082 802 = true :=
  row_decoded_column integerGrams directData pair0082 pair0802 802 pair_query0802.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0082 pair0802 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0082 pair0802 1 16 13 22 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0082.permutations
    pair_query0802.permutations (row_hnum_of_cached_queries integerGrams directData pair0082 pair0802 82 802 10 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0082
    pair_query0802 holo_map010 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 13 22 16 64 1 1 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0080 ordered_query1490 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    22 13 16 74 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0089 ordered_query0887 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 13 22 1 74 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1085
    ordered_query1475 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 22 13 1 64 1 4 11 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1094 ordered_query0872 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0171
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0082_1296 :
    rowColumnCheck integerGrams directData pair0082 1296 = true :=
  row_decoded_column integerGrams directData pair0082 pair1296 1296 pair_query1296.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0082 pair1296 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0082 pair1296 1 16 23 31 0 0 0 0 0 pair_query0082.permutations pair_query1296.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0082 pair1296 82 1296 10 2 1 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0082 pair_query1296 holo_map010 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 23
    31 16 42 2 1 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0090 ordered_query2093 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 31 23 16 32 1 1 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0098 ordered_query1557 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 23 31 1 32 1 30 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1095 ordered_query2078
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 31 23 1 42 2 20 10 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query1103 ordered_query1542 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
