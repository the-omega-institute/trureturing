/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch005.coefficient_0284_0284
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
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

theorem coefficient_0284_0284 :
    rowColumnCheck integerGrams directData pair0284 284 = true :=
  row_decoded_column integerGrams directData pair0284 pair0284 284 pair_query0284.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0284 pair0284 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0284 pair0284 4 26 4 26 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0284.permutations
    pair_query0284.permutations (row_hnum_of_cached_queries integerGrams directData pair0284 pair0284 284 284 166 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0284
    pair_query0284 holo_map166 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 26 26 0 0 4 26 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query1768 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0294 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 26 4 26 166 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0294 ordered_query0294 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 4 26 4 166 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query1746 ordered_query1746 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26
    26 4 4 0 0 26 4 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1768 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1746 (by decide +kernel) )) scalar030_06)

theorem coefficient_0284_0345 :
    rowColumnCheck integerGrams directData pair0284 345 = true :=
  row_decoded_column integerGrams directData pair0284 pair0345 345 pair_query0345.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0284 pair0345 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0284 pair0345 4 26 5 25 0 0 0 0 0 pair_query0284.permutations pair_query0345.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0284 pair0345 284 345 166 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0284 pair_query0345 holo_map166 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 5
    25 26 8 1 1 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0273 ordered_query1701 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0065 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 25 5 26 174 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0293 ordered_query0361 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0021
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 5 25 4 174 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1747 ordered_query1679 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 25 5 4 8 1 35 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1767 ordered_query0339 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1411 (by decide +kernel) )) scalar065_10)

theorem coefficient_0284_0405 :
    rowColumnCheck integerGrams directData pair0284 405 = true :=
  row_decoded_column integerGrams directData pair0284 pair0405 405 pair_query0405.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0284 pair0405 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0284 pair0405 4 26 6 24 0 0 0 0 0 pair_query0284.permutations pair_query0405.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0284 pair0405 284 405 166 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0284 pair_query0405 holo_map166 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 6
    24 26 136 1 1 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0274 ordered_query1634 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0065 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 24 6 26 46 3 1 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0292 ordered_query0428 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 6 24 4 46 3 10 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1748 ordered_query1612 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 24 6 4 136 1 35 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1766 ordered_query0406 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1411 (by decide +kernel) )) scalar065_10)

theorem coefficient_0284_0464 :
    rowColumnCheck integerGrams directData pair0284 464 = true :=
  row_decoded_column integerGrams directData pair0284 pair0464 464 pair_query0464.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0284 pair0464 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0284
    pair0464 4 26 7 23 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0284.permutations pair_query0464.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0284 pair0464 284 464 166 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0284 pair_query0464 holo_map166
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 7 23 26 128 1 1 5 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0275 ordered_query1567 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 23 7 26 38 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0291 ordered_query0495 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0032 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 26 7 23 4 38 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1749 ordered_query1545 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 23 7 4 128 1 15 11 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1765 ordered_query0473 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0611 (by decide +kernel) )) scalar030_03)

theorem coefficient_0284_0700 :
    rowColumnCheck integerGrams directData pair0284 700 = true :=
  row_decoded_column integerGrams directData pair0284 pair0700 700 pair_query0700.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0284 pair0700 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0284 pair0700 4 26 11 29 0 0 0 0 0 pair_query0284.permutations pair_query0700.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0284 pair0700 284 700 166 3 1 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0284 pair_query0700 holo_map166 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 11 29
    26 192 2 24 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0279 ordered_query1969 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 29 11 26 102 2 8 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0297 ordered_query0763 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 11 29 4 102 2 13 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1753 ordered_query1947 mixed_map102 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 29 11 4 192 2 3 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1771 ordered_query0741 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0105 (by decide +kernel) )) scalar065_10)

theorem coefficient_0284_0913 :
    rowColumnCheck integerGrams directData pair0284 913 = true :=
  row_decoded_column integerGrams directData pair0284 pair0913 913 pair_query0913.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0284 pair0913 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0284 pair0913 4 26 15 28 0 0 0 0 0 pair_query0284.permutations pair_query0913.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0284 pair0913 284 913 166 3 1 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0284 pair_query0913 holo_map166 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 15 28
    26 196 2 20 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0283 ordered_query1902 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 28 15 26 98 2 9 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0296 ordered_query1031 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 15 28 4 98 2 13 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1757 ordered_query1880 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 28 15 4 196 2 3 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1770 ordered_query1009 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) )) scalar065_10)

theorem coefficient_0284_1117 :
    rowColumnCheck integerGrams directData pair0284 1117 = true :=
  row_decoded_column integerGrams directData pair0284 pair1117 1117 pair_query1117.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0284 pair1117 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0284 pair1117 4 26 19 34 0 0 0 0 0 pair_query0284.permutations pair_query1117.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0284 pair1117 284 1117 166 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0284 pair_query1117 holo_map166 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    19 34 26 134 3 1 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0287 ordered_query2304 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 34 19 26 32 1 4 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0302 ordered_query1299 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 19 34 4 32 1 23 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1761 ordered_query2282
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0934 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 34 19 4 134 3 14 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1776 ordered_query1277 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0284_1163 :
    rowColumnCheck integerGrams directData pair0284 1163 = true :=
  row_decoded_column integerGrams directData pair0284 pair1163 1163 pair_query1163.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0284 pair1163 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0284 pair1163 4 26 20 33 0 0 0 0 0 pair_query0284.permutations pair_query1163.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0284 pair1163 284 1163 166 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0284 pair_query1163 holo_map166 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    20 33 26 2 1 4 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0288 ordered_query2237 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0193 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 33 20 26 164 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0301 ordered_query1366 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 20 33 4 164 3 14 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1762 ordered_query2215 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 33 20 4 2 1 23 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1775 ordered_query1344
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0934 (by decide +kernel) )) scalar065_10)

theorem coefficient_0285_0023 :
    rowColumnCheck integerGrams directData pair0285 23 = true :=
  row_decoded_column integerGrams directData pair0285 pair0023 23 pair_query0023.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair0023 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0285 pair0023 4 27 0 23 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0285.permutations
    pair_query0023.permutations (row_hnum_of_cached_queries integerGrams directData pair0285 pair0023 285 23 34 1 4 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0285
    pair_query0023 holo_map034 holo_dim1 holo_nums1 entry_holo1_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0 23 27 4 1 10 5 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0268 ordered_query1568 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0405 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    23 0 27 38 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0291 ordered_query0027 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 0 23 4 38 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query1809
    ordered_query1545 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 23 0 4 4 1 15 0 40 1 1
    (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query1832 ordered_query0004 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0600
    (by decide +kernel) )) scalar057_05)

theorem coefficient_0285_0090 :
    rowColumnCheck integerGrams directData pair0285 90 = true :=
  row_decoded_column integerGrams directData pair0285 pair0090 90 pair_query0090.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair0090 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0285
    pair0090 4 27 1 24 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0285.permutations pair_query0090.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0285 pair0090 285 90 34 1 4 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0285 pair_query0090 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 1 24 27 12 2 10 3 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0269 ordered_query1635 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 24 1 27 46 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0292 ordered_query0094 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 27 1 24 4 46 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1810 ordered_query1612 mixed_map046
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 24 1 4 12 2 12 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1833 ordered_query0071 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0337 (by decide +kernel) )) scalar057_04)

theorem coefficient_0285_0156 :
    rowColumnCheck integerGrams directData pair0285 156 = true :=
  row_decoded_column integerGrams directData pair0285 pair0156 156 pair_query0156.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair0156 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0285
    pair0156 4 27 2 25 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0285.permutations pair_query0156.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0285 pair0156 285 156 34 1 4 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0285 pair_query0156 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 2 25 27 140 2 10 3 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0270 ordered_query1702 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 25 2 27 174 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0293 ordered_query0161 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 27 2 25 4 174 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1811 ordered_query1679 mixed_map174
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 25 2 4 140 2 12 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1834 ordered_query0138 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0337 (by decide +kernel) )) scalar057_04)

theorem coefficient_0285_0221 :
    rowColumnCheck integerGrams directData pair0285 221 = true :=
  row_decoded_column integerGrams directData pair0285 pair0221 221 pair_query0221.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair0221 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0285
    pair0221 4 27 3 26 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0285.permutations pair_query0221.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0285 pair0221 285 221 34 1 4 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0285 pair_query0221 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 3 26 27 132 2 10 3 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0271 ordered_query1769 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 26 3 27 166 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0294 ordered_query0228 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 27 3 26 4 166 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1812 ordered_query1746 mixed_map166
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 26 3 4 132 2 12 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1835 ordered_query0205 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0337 (by decide +kernel) )) scalar057_04)

theorem coefficient_0285_0285 :
    rowColumnCheck integerGrams directData pair0285 285 = true :=
  row_decoded_column integerGrams directData pair0285 pair0285 285 pair_query0285.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair0285 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0285 pair0285 4 27 4 27 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0285.permutations
    pair_query0285.permutations (row_hnum_of_cached_queries integerGrams directData pair0285 pair0285 285 285 34 1 4 4 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0285
    pair_query0285 holo_map034 holo_dim1 holo_nums1 entry_holo1_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 27 27 0 0 4 27 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query1836 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0295 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 27 4 27 34 1 4 4 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0295 ordered_query0295 First066Data.first066_mixed_map034
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 4 27 4 34 1 14 14 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query1813 ordered_query1813 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0574 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 27 4 4 0 0 27 4 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query1836 ordered_query0272
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1813 (by decide +kernel) )) scalar057_06)

theorem coefficient_0285_0528 :
    rowColumnCheck integerGrams directData pair0285 528 = true :=
  row_decoded_column integerGrams directData pair0285 pair0528 528 pair_query0528.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair0528 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0285 pair0528 4 27 8 28 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0285.permutations
    pair_query0528.permutations (row_hnum_of_cached_queries integerGrams directData pair0285 pair0528 285 528 34 1 4 5 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0285
    pair_query0528 holo_map034 holo_dim1 holo_nums1 entry_holo1_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 8 28 27 64 1 30 25 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0276 ordered_query1903 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1225 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 28 8 27 98 2 9 8 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0296 ordered_query0563 mixed_map098
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 8 28 4 98 2 19 18 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query1817 ordered_query1880 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0550 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 28 8 4 64 1 35 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query1837 ordered_query0540 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1420 (by decide +kernel) )) scalar057_01)

theorem coefficient_0285_0755 :
    rowColumnCheck integerGrams directData pair0285 755 = true :=
  row_decoded_column integerGrams directData pair0285 pair0755 755 pair_query0755.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair0755 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0285 pair0755 4 27 12 29 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0285.permutations
    pair_query0755.permutations (row_hnum_of_cached_queries integerGrams directData pair0285 pair0755 285 755 34 1 4 6 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0285
    pair_query0755 holo_map034 holo_dim1 holo_nums1 entry_holo1_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 12 29 27 68 1 20 35 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0280 ordered_query1970 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0835 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 29 12 27 102 2 8 9 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0297 ordered_query0831 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 12 29 4 102 2 18 19 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query1821 ordered_query1947 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 29 12 4 68 1 25 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query1838 ordered_query0808 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1030 (by decide +kernel) )) scalar057_01)

theorem coefficient_0285_0966 :
    rowColumnCheck integerGrams directData pair0285 966 = true :=
  row_decoded_column integerGrams directData pair0285 pair0966 966 pair_query0966.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair0966 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0285 pair0966 4 27 16 30 0 0 0 0 0 pair_query0285.permutations pair_query0966.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0285 pair0966 285 966 34 1 4 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0285 pair_query0966 holo_map034 holo_dim1 holo_nums1 entry_holo1_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    16 30 27 6 2 1 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0284 ordered_query2037 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 30 16 27 36 2 1 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0298 ordered_query1099 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 16 30 4 36 2 21 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1825 ordered_query2014
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 30 16 4 6 2 21 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1839 ordered_query1076 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) )) scalar065_10)

theorem coefficient_0285_1017 :
    rowColumnCheck integerGrams directData pair0285 1017 = true :=
  row_decoded_column integerGrams directData pair0285 pair1017 1017 pair_query1017.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair1017 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0285 pair1017 4 27 17 31 0 0 0 0 0 pair_query0285.permutations pair_query1017.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0285 pair1017 285 1017 34 1 4 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0285 pair_query1017 holo_map034 holo_dim1 holo_nums1 entry_holo1_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    17 31 27 14 3 1 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0285 ordered_query2104 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 31 17 27 44 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0299 ordered_query1166 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 17 31 4 44 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1826 ordered_query2081 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 31 17 4 14 3 15 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1840 ordered_query1143 mixed_map014
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_0285_1067 :
    rowColumnCheck integerGrams directData pair0285 1067 = true :=
  row_decoded_column integerGrams directData pair0285 pair1067 1067 pair_query1067.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair1067 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0285 pair1067 4 27 18 32 0 0 0 0 0 pair_query0285.permutations pair_query1067.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0285 pair1067 285 1067 34 1 4 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0285 pair_query1067 holo_map034 holo_dim1 holo_nums1 entry_holo1_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    18 32 27 142 3 1 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0286 ordered_query2171 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 32 18 27 172 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0300 ordered_query1233 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 18 32 4 172 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1827 ordered_query2148 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 32 18 4 142 3 15 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1841 ordered_query1210 mixed_map142
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_0285_1116 :
    rowColumnCheck integerGrams directData pair0285 1116 = true :=
  row_decoded_column integerGrams directData pair0285 pair1116 1116 pair_query1116.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair1116 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0285 pair1116 4 27 19 33 0 0 0 0 0 pair_query0285.permutations pair_query1116.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0285 pair1116 285 1116 34 1 4 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0285 pair_query1116 holo_map034 holo_dim1 holo_nums1 entry_holo1_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    19 33 27 134 3 1 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0287 ordered_query2238 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 33 19 27 164 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0301 ordered_query1300 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 19 33 4 164 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1828 ordered_query2215 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 33 19 4 134 3 15 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1842 ordered_query1277 mixed_map134
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_0285_1164 :
    rowColumnCheck integerGrams directData pair0285 1164 = true :=
  row_decoded_column integerGrams directData pair0285 pair1164 1164 pair_query1164.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair1164 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0285 pair1164 4 27 20 34 0 0 0 0 0 pair_query0285.permutations pair_query1164.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0285 pair1164 285 1164 34 1 4 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0285 pair_query1164 holo_map034 holo_dim1 holo_nums1 entry_holo1_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    20 34 27 2 1 4 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0288 ordered_query2305 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0194 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 34 20 27 32 1 4 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0302 ordered_query1367 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 20 34 4 32 1 24 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1829 ordered_query2282
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0974 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 34 20 4 2 1 24 14 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query1843 ordered_query1344 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0974 (by decide +kernel) )) scalar065_10)

theorem coefficient_0285_1211 :
    rowColumnCheck integerGrams directData pair0285 1211 = true :=
  row_decoded_column integerGrams directData pair0285 pair1211 1211 pair_query1211.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair1211 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0285 pair1211 4 27 21 35 0 0 0 0 0 pair_query0285.permutations pair_query1211.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0285 pair1211 285 1211 34 1 4 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0285 pair_query1211 holo_map034 holo_dim1 holo_nums1 entry_holo1_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    21 35 27 66 2 9 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0289 ordered_query2372 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 35 21 27 96 2 9 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0303 ordered_query1434 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 21 35 4 96 2 23 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1830 ordered_query2349
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 35 21 4 66 2 23 18 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1844 ordered_query1411 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) )) scalar065_10)

theorem coefficient_0285_1257 :
    rowColumnCheck integerGrams directData pair0285 1257 = true :=
  row_decoded_column integerGrams directData pair0285 pair1257 1257 pair_query1257.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair1257 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0285 pair1257 4 27 22 36 0 0 0 0 0 pair_query0285.permutations pair_query1257.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0285 pair1257 285 1257 34 1 4 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0285 pair_query1257 holo_map034 holo_dim1 holo_nums1 entry_holo1_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    22 36 27 70 2 8 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0290 ordered_query2439 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 36 22 27 100 2 8 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0304 ordered_query1501 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 22 36 4 100 2 22 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1831 ordered_query2416
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 36 22 4 70 2 22 19 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1845 ordered_query1478 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) )) scalar065_10)

theorem coefficient_0285_1821 :
    rowColumnCheck integerGrams directData pair0285 1821 = true :=
  row_decoded_column integerGrams directData pair0285 pair1821 1821 pair_query1821.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair1821 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0285
    pair1821 4 27 37 45 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0285.permutations pair_query1821.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0285 pair1821 285 1821 34 1 4 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0285 pair_query1821 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 37 45 27 5 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0305 ordered_query3042 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 45 37 27 39 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0313 ordered_query2506 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 27 37 45 4 39 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1846 ordered_query3019 mixed_map039
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 45 37 4 5 2 6 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1854 ordered_query2483 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0285_2004 :
    rowColumnCheck integerGrams directData pair0285 2004 = true :=
  row_decoded_column integerGrams directData pair0285 pair2004 2004 pair_query2004.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair2004 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0285 pair2004 4 27 44 46 0 0 0 0 0 pair_query0285.permutations pair_query2004.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0285 pair2004 285 2004 34 1 4 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0285 pair_query2004 holo_map034 holo_dim1 holo_nums1 entry_holo1_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    44 46 27 7 3 0 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0312 ordered_query3109 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 46 44 27 37 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0314 ordered_query2975 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 44 46 4 37 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1853 ordered_query3086
    First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 46 44 4 7 3 5 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1855 ordered_query2952 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0285_2076 :
    rowColumnCheck integerGrams directData pair0285 2076 = true :=
  row_decoded_column integerGrams directData pair0285 pair2076 2076 pair_query2076.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair2076 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0285
    pair2076 4 27 47 55 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0285.permutations pair_query2076.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0285 pair2076 285 2076 34 1 4 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0285 pair_query2076 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 47 55 27 21 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0315 ordered_query3712 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 55 47 27 55 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0323 ordered_query3176 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 27 47 55 4 55 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1856 ordered_query3689 mixed_map055
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 55 47 4 21 2 6 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1864 ordered_query3153 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0285_2189 :
    rowColumnCheck integerGrams directData pair0285 2189 = true :=
  row_decoded_column integerGrams directData pair0285 pair2189 2189 pair_query2189.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair2189 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0285 pair2189 4 27 54 56 0 0 0 0 0 pair_query0285.permutations pair_query2189.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0285 pair2189 285 2189 34 1 4 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0285 pair_query2189 holo_map034 holo_dim1 holo_nums1 entry_holo1_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    54 56 27 23 3 0 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0322 ordered_query3779 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 56 54 27 53 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0324 ordered_query3645 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 54 56 4 53 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1863 ordered_query3756
    First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 56 54 4 23 3 5 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1865 ordered_query3622 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0285_2231 :
    rowColumnCheck integerGrams directData pair0285 2231 = true :=
  row_decoded_column integerGrams directData pair0285 pair2231 2231 pair_query2231.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair2231 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0285
    pair2231 4 27 57 65 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0285.permutations pair_query2231.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0285 pair2231 285 2231 34 1 4 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0285 pair_query2231 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 57 65 27 20 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0325 ordered_query4382 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 65
    57 27 54 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0333 ordered_query3846 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 57 65 4 54 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query1866 ordered_query4359 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 65
    57 4 20 2 6 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1874 ordered_query3823 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0285_2274 :
    rowColumnCheck integerGrams directData pair0285 2274 = true :=
  row_decoded_column integerGrams directData pair0285 pair2274 2274 pair_query2274.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair2274 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0285 pair2274 4 27 64 66 0 0 0 0 0 pair_query0285.permutations pair_query2274.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0285 pair2274 285 2274 34 1 4 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0285 pair_query2274 holo_map034 holo_dim1 holo_nums1 entry_holo1_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    64 66 27 22 3 0 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0332 ordered_query4449 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 66 64 27 52 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0334 ordered_query4315 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 64 66 4 52 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1873 ordered_query4426
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 66 64 4 22 3 5 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1875 ordered_query4292 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0286_0029 :
    rowColumnCheck integerGrams directData pair0286 29 = true :=
  row_decoded_column integerGrams directData pair0286 pair0029 29 pair_query0029.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0286 pair0029 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0286 pair0029 4 28 0 29 0 0 0 0 0 pair_query0286.permutations pair_query0029.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0286 pair0029 286 29 98 2 9 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0286 pair_query0029 holo_map098 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0
    29 28 4 1 10 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0268 ordered_query1971 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0435 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 29 0 28 102 2 8 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0297 ordered_query0028 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0224
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 0 29 4 102 2 17 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1876 ordered_query1947 mixed_map102 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 29 0 4 4 1 25 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1905 ordered_query0004 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1000 (by decide +kernel) )) scalar065_10)

theorem coefficient_0286_0286 :
    rowColumnCheck integerGrams directData pair0286 286 = true :=
  row_decoded_column integerGrams directData pair0286 pair0286 286 pair_query0286.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0286 pair0286 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0286 pair0286 4 28 4 28 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0286.permutations
    pair_query0286.permutations (row_hnum_of_cached_queries integerGrams directData pair0286 pair0286 286 286 98 2 9 9 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0286
    pair_query0286 holo_map098 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 28 28 0 0 4 28 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0296 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 28 4 28 98 2 9 9 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0296 ordered_query0296 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 4 28 4 98 2 18 18 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query1880 ordered_query1880 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    28 4 4 0 0 28 4 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query1904 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1880 (by decide +kernel) )) scalar047_03)

theorem coefficient_0286_0527 :
    rowColumnCheck integerGrams directData pair0286 527 = true :=
  row_decoded_column integerGrams directData pair0286 pair0527 527 pair_query0527.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0286 pair0527 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0286 pair0527 4 28 8 27 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0286.permutations
    pair_query0527.permutations (row_hnum_of_cached_queries integerGrams directData pair0286 pair0527 286 527 98 2 9 8 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0286 pair_query0527 holo_map098 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 8 27 28 64 1 30 35 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0276 ordered_query1837 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1235 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 27 8 28 34 1 4 5 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0295 ordered_query0564 First066Data.first066_mixed_map034
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 8 27 4 34 1 15 14 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query1884 ordered_query1813 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0614 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 27 8 4 64 1 25 20 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1903 ordered_query0540 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1020 (by decide +kernel) )) scalar030_02)

theorem coefficient_0286_0749 :
    rowColumnCheck integerGrams directData pair0286 749 = true :=
  row_decoded_column integerGrams directData pair0286 pair0749 749 pair_query0749.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0286 pair0749 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0286 pair0749 4 28 12 23 0 0 0 0 0 pair_query0286.permutations pair_query0749.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0286 pair0749 286 749 98 2 9 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0286 pair_query0749 holo_map098 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 12
    23 28 68 1 20 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0280 ordered_query1569 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0805 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 23 12 28 38 2 1 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0291 ordered_query0832 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 12 23 4 38 2 18 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1888 ordered_query1545 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 23 12 4 68 1 15 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1899 ordered_query0808 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0630 (by decide +kernel) )) scalar065_10)

theorem coefficient_0286_0804 :
    rowColumnCheck integerGrams directData pair0286 804 = true :=
  row_decoded_column integerGrams directData pair0286 pair0804 804 pair_query0804.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0286 pair0804 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0286 pair0804 4 28 13 24 0 0 0 0 0 pair_query0286.permutations pair_query0804.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0286 pair0804 286 804 98 2 9 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0286 pair_query0804 holo_map098 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 13
    24 28 76 2 20 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0281 ordered_query1636 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0563 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 24 13 28 46 3 1 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0292 ordered_query0899 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 13 24 4 46 3 12 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1889 ordered_query1612 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 24 13 4 76 2 12 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1900 ordered_query0875 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0361 (by decide +kernel) )) scalar065_10)

theorem coefficient_0286_0858 :
    rowColumnCheck integerGrams directData pair0286 858 = true :=
  row_decoded_column integerGrams directData pair0286 pair0858 858 pair_query0858.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0286 pair0858 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0286 pair0858 4 28 14 25 0 0 0 0 0 pair_query0286.permutations pair_query0858.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0286 pair0858 286 858 98 2 9 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0286 pair_query0858 holo_map098 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 14
    25 28 204 2 20 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0282 ordered_query1703 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0563 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 25 14 28 174 3 1 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0293 ordered_query0966 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 14 25 4 174 3 12 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1890 ordered_query1679 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 25 14 4 204 2 12 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1901 ordered_query0942
    mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0361 (by decide +kernel) )) scalar065_10)

theorem coefficient_0286_0911 :
    rowColumnCheck integerGrams directData pair0286 911 = true :=
  row_decoded_column integerGrams directData pair0286 pair0911 911 pair_query0911.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0286 pair0911 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0286 pair0911 4 28 15 26 0 0 0 0 0 pair_query0286.permutations pair_query0911.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0286 pair0911 286 911 98 2 9 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0286 pair_query0911 holo_map098 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 15
    26 28 196 2 20 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0283 ordered_query1770 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0563 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 26 15 28 166 3 1 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0294 ordered_query1033 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 15 26 4 166 3 12 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1891 ordered_query1746 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 26 15 4 196 2 12 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1902 ordered_query1009
    mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0361 (by decide +kernel) )) scalar065_10)

theorem coefficient_0286_0972 :
    rowColumnCheck integerGrams directData pair0286 972 = true :=
  row_decoded_column integerGrams directData pair0286 pair0972 972 pair_query0972.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0286 pair0972 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0286 pair0972 4 28 16 36 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0286.permutations
    pair_query0972.permutations (row_hnum_of_cached_queries integerGrams directData pair0286 pair0972 286 972 98 2 9 10 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0286
    pair_query0972 holo_map098 holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 16 36 28 6 2 1 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0284 ordered_query2440 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    36 16 28 100 2 8 24 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0304 ordered_query1100 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 16 36 4 100 2 21 19 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query1892 ordered_query2416 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 28 36 16 4 6 2 22 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query1912 ordered_query1076 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) )) scalar047_00)

theorem coefficient_0286_1165 :
    rowColumnCheck integerGrams directData pair0286 1165 = true :=
  row_decoded_column integerGrams directData pair0286 pair1165 1165 pair_query1165.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0286 pair1165 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0286 pair1165 4 28 20 35 0 0 0 0 0 pair_query0286.permutations pair_query1165.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0286 pair1165 286 1165 98 2 9 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0286 pair_query1165 holo_map098 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    20 35 28 2 1 4 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0288 ordered_query2373 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0195 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 35 20 28 96 2 9 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0303 ordered_query1368 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 20 35 4 96 2 22 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1896 ordered_query2349
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 35 20 4 2 1 25 14 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query1911 ordered_query1344 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1014 (by decide +kernel) )) scalar065_10)

theorem coefficient_0286_1210 :
    rowColumnCheck integerGrams directData pair0286 1210 = true :=
  row_decoded_column integerGrams directData pair0286 pair1210 1210 pair_query1210.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0286 pair1210 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0286 pair1210 4 28 21 34 0 0 0 0 0 pair_query0286.permutations pair_query1210.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0286 pair1210 286 1210 98 2 9 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0286 pair_query1210 holo_map098 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    21 34 28 66 2 9 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0289 ordered_query2306 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 34 21 28 32 1 4 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0302 ordered_query1435 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 21 34 4 32 1 25 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1897 ordered_query2282
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 34 21 4 66 2 22 18 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1910 ordered_query1411 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) )) scalar065_10)

theorem coefficient_0286_1251 :
    rowColumnCheck integerGrams directData pair0286 1251 = true :=
  row_decoded_column integerGrams directData pair0286 pair1251 1251 pair_query1251.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0286 pair1251 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0286
    pair1251 4 28 22 30 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0286.permutations pair_query1251.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0286 pair1251 286 1251 98 2 9 11 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0286 pair_query1251
    holo_map098 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 22 30 28 70 2 8 24 28 (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165
    IntegerQuarticData.mixed2 ordered_query0290 ordered_query2038 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    30 22 28 36 2 1 27 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0298 ordered_query1502 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 22 30 4 36 2 22 10 28 (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730
    IntegerQuarticData.mixed2 ordered_query1898 ordered_query2014 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 28 30 22 4 70 2 21 19 28 1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query1906 ordered_query1478 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) )) scalar030_01)

theorem coefficient_0286_1980 :
    rowColumnCheck integerGrams directData pair0286 1980 = true :=
  row_decoded_column integerGrams directData pair0286 pair1980 1980 pair_query1980.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0286 pair1980 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0286 pair1980 4 28 43 45 0 0 0 0 0 pair_query0286.permutations pair_query1980.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0286 pair1980 286 1980 98 2 9 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0286 pair_query1980 holo_map098 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    43 45 28 69 2 8 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0311 ordered_query3043 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 45 43 28 39 3 0 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0313 ordered_query2909 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 43 45 4 39 3 3 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1919 ordered_query3019 mixed_map039 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 45 43 4 69 2 6 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1921 ordered_query2885 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0286_2175 :
    rowColumnCheck integerGrams directData pair0286 2175 = true :=
  row_decoded_column integerGrams directData pair0286 pair2175 2175 pair_query2175.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0286 pair2175 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0286 pair2175 4 28 53 55 0 0 0 0 0 pair_query0286.permutations pair_query2175.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0286 pair2175 286 2175 98 2 9 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0286 pair_query2175 holo_map098 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    53 55 28 85 2 8 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0321 ordered_query3713 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 55 53 28 55 3 0 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0323 ordered_query3579 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 53 55 4 55 3 3 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1929 ordered_query3689 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 55 53 4 85 2 6 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1931 ordered_query3555 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0286_2270 :
    rowColumnCheck integerGrams directData pair0286 2270 = true :=
  row_decoded_column integerGrams directData pair0286 pair2270 2270 pair_query2270.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0286 pair2270 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0286 pair2270 4 28 63 65 0 0 0 0 0 pair_query0286.permutations pair_query2270.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0286 pair2270 286 2270 98 2 9 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0286 pair_query2270 holo_map098 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    63 65 28 84 2 8 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0331 ordered_query4383 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 65 63 28 54 3 0 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0333 ordered_query4249 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 63 65 4 54 3 3 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1939 ordered_query4359
    First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 65 63 4 84 2 6 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1941 ordered_query4225 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0287_0028 :
    rowColumnCheck integerGrams directData pair0287 28 = true :=
  row_decoded_column integerGrams directData pair0287 pair0028 28 pair_query0028.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0287 pair0028 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0287 pair0028 4 29 0 28 0 0 0 0 0 pair_query0287.permutations pair_query0028.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0287 pair0028 287 28 102 2 8 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0287 pair_query0028 holo_map102 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0
    28 29 4 1 10 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0268 ordered_query1905 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0425 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 28 0 29 98 2 9 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0296 ordered_query0029 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0252 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 29 0 28 4 98 2 17 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1943 ordered_query1880 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 28 0 4 4 1 35 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1971 ordered_query0004 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1400 (by decide +kernel) )) scalar065_10)

theorem coefficient_0287_0287 :
    rowColumnCheck integerGrams directData pair0287 287 = true :=
  row_decoded_column integerGrams directData pair0287 pair0287 287 pair_query0287.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0287 pair0287 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0287 pair0287 4 29 4 29 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0287.permutations
    pair_query0287.permutations (row_hnum_of_cached_queries integerGrams directData pair0287 pair0287 287 287 102 2 8 8 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0287
    pair_query0287 holo_map102 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 29 29 0 0 4 29 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query1972 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0297 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 29 4 29 102 2 8 8 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0297 ordered_query0297 mixed_map102 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 4 29 4 102 2 19 19 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query1947 ordered_query1947 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    29 4 4 0 0 29 4 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query1972 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1947 (by decide +kernel) )) scalar047_03)

theorem coefficient_0287_0523 :
    rowColumnCheck integerGrams directData pair0287 523 = true :=
  row_decoded_column integerGrams directData pair0287 pair0523 523 pair_query0523.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0287 pair0523 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0287 pair0523 4 29 8 23 0 0 0 0 0 pair_query0287.permutations pair_query0523.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0287 pair0523 287 523 102 2 8 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0287 pair_query0523 holo_map102 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 8
    23 29 64 1 30 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0276 ordered_query1570 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1205 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 23 8 29 38 2 1 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0291 ordered_query0565 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 8 23 4 38 2 19 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1951 ordered_query1545 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 23 8 4 64 1 15 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1966 ordered_query0540 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0620 (by decide +kernel) )) scalar065_10)

theorem coefficient_0287_0582 :
    rowColumnCheck integerGrams directData pair0287 582 = true :=
  row_decoded_column integerGrams directData pair0287 pair0582 582 pair_query0582.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0287 pair0582 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0287 pair0582 4 29 9 24 0 0 0 0 0 pair_query0287.permutations pair_query0582.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0287 pair0582 287 582 102 2 8 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0287 pair_query0582 holo_map102 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 9
    24 29 72 2 24 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0277 ordered_query1637 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0675 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 24 9 29 46 3 1 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0292 ordered_query0632 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 9 24 4 46 3 13 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1952 ordered_query1612 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 24 9 4 72 2 12 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1967 ordered_query0607 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0357 (by decide +kernel) )) scalar065_10)

theorem coefficient_0287_0640 :
    rowColumnCheck integerGrams directData pair0287 640 = true :=
  row_decoded_column integerGrams directData pair0287 pair0640 640 pair_query0640.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0287 pair0640 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0287 pair0640 4 29 10 25 0 0 0 0 0 pair_query0287.permutations pair_query0640.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0287 pair0640 287 640 102 2 8 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0287 pair_query0640 holo_map102 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    10 25 29 200 2 24 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0278 ordered_query1704 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0675 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 25 10 29 174 3 1 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0293 ordered_query0699 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 10 25 4 174 3 13 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1953 ordered_query1679 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 25 10 4 200 2 12 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1968 ordered_query0674
    mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0357 (by decide +kernel) )) scalar065_10)

theorem coefficient_0287_0697 :
    rowColumnCheck integerGrams directData pair0287 697 = true :=
  row_decoded_column integerGrams directData pair0287 pair0697 697 pair_query0697.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0287 pair0697 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0287 pair0697 4 29 11 26 0 0 0 0 0 pair_query0287.permutations pair_query0697.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0287 pair0697 287 697 102 2 8 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0287 pair_query0697 holo_map102 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    11 26 29 192 2 24 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0279 ordered_query1771 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0675 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 26 11 29 166 3 1 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0294 ordered_query0766 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 11 26 4 166 3 13 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1954 ordered_query1746 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 26 11 4 192 2 12 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1969 ordered_query0741
    mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0357 (by decide +kernel) )) scalar065_10)

theorem coefficient_0287_0753 :
    rowColumnCheck integerGrams directData pair0287 753 = true :=
  row_decoded_column integerGrams directData pair0287 pair0753 753 pair_query0753.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0287 pair0753 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0287 pair0753 4 29 12 27 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0287.permutations
    pair_query0753.permutations (row_hnum_of_cached_queries integerGrams directData pair0287 pair0753 287 753 102 2 8 9 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0287 pair_query0753 holo_map102 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 12 27 29 68 1 20 25 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0280 ordered_query1838 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0825 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 27 12 29 34 1 4 6 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0295 ordered_query0833 First066Data.first066_mixed_map034
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 12 27 4 34 1 16 14 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query1955 ordered_query1813 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0654 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 27 12 4 68 1 35 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1970 ordered_query0808 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1430 (by decide +kernel) )) scalar030_02)

theorem coefficient_0287_0971 :
    rowColumnCheck integerGrams directData pair0287 971 = true :=
  row_decoded_column integerGrams directData pair0287 pair0971 971 pair_query0971.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0287 pair0971 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0287
    pair0971 4 29 16 35 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0287.permutations pair_query0971.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0287 pair0971 287 971 102 2 8 10 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0287 pair_query0971
    holo_map102 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 16 35 29 6 2 1 26 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0284 ordered_query2374 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 35 16 29 96 2 9 24 28 (-1)
    (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0303 ordered_query1101 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 16 35 4 96 2 21 18 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query1959
    ordered_query2349 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0606 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 35 16 4 6 2 23 10 28
    1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query1978 ordered_query1076 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0654
    (by decide +kernel) )) scalar047_01)

theorem coefficient_0287_1166 :
    rowColumnCheck integerGrams directData pair0287 1166 = true :=
  row_decoded_column integerGrams directData pair0287 pair1166 1166 pair_query1166.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0287 pair1166 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0287 pair1166 4 29 20 36 0 0 0 0 0 pair_query0287.permutations pair_query1166.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0287 pair1166 287 1166 102 2 8 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0287 pair_query1166 holo_map102 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    20 36 29 2 1 4 36 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0288 ordered_query2441 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0196 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 36 20 29 100 2 8 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0304 ordered_query1369 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 20 36 4 100 2 23 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1963 ordered_query2416
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 36 20 4 2 1 26 14 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query1979 ordered_query1344 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1054 (by decide +kernel) )) scalar065_10)

theorem coefficient_0287_1206 :
    rowColumnCheck integerGrams directData pair0287 1206 = true :=
  row_decoded_column integerGrams directData pair0287 pair1206 1206 pair_query1206.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0287 pair1206 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0287 pair1206 4 29 21 30 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0287.permutations
    pair_query1206.permutations (row_hnum_of_cached_queries integerGrams directData pair0287 pair1206 287 1206 102 2 8 11 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0287
    pair_query1206 holo_map102 holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 21 30 29 66 2 9 24 28 (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165)
    IntegerQuarticData.mixed2 ordered_query0289 ordered_query2039 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    30 21 29 36 2 1 26 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0298 ordered_query1436 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 21 30 4 36 2 23 10 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query1964 ordered_query2014 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0654 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 29 30 21 4 66 2 21 18 28 1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query1973 ordered_query1411 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0606 (by decide +kernel) )) scalar030_00)

theorem coefficient_0287_1255 :
    rowColumnCheck integerGrams directData pair0287 1255 = true :=
  row_decoded_column integerGrams directData pair0287 pair1255 1255 pair_query1255.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0287 pair1255 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0287 pair1255 4 29 22 34 0 0 0 0 0 pair_query0287.permutations pair_query1255.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0287 pair1255 287 1255 102 2 8 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0287 pair_query1255 holo_map102 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    22 34 29 70 2 8 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0290 ordered_query2307 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 34 22 29 32 1 4 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0302 ordered_query1503 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 22 34 4 32 1 26 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1965 ordered_query2282
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 34 22 4 70 2 23 19 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1977 ordered_query1478 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0287_1956 :
    rowColumnCheck integerGrams directData pair0287 1956 = true :=
  row_decoded_column integerGrams directData pair0287 pair1956 1956 pair_query1956.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0287 pair1956 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0287 pair1956 4 29 42 45 0 0 0 0 0 pair_query0287.permutations pair_query1956.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0287 pair1956 287 1956 102 2 8 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0287 pair_query1956 holo_map102 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    42 45 29 65 2 9 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0310 ordered_query3044 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 45 42 29 39 3 0 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0313 ordered_query2843 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 42 45 4 39 3 4 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1985 ordered_query3019 mixed_map039 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 45 42 4 65 2 6 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1988 ordered_query2818 mixed_map065
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0287_2161 :
    rowColumnCheck integerGrams directData pair0287 2161 = true :=
  row_decoded_column integerGrams directData pair0287 pair2161 2161 pair_query2161.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0287 pair2161 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0287 pair2161 4 29 52 55 0 0 0 0 0 pair_query0287.permutations pair_query2161.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0287 pair2161 287 2161 102 2 8 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0287 pair_query2161 holo_map102 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    52 55 29 81 2 9 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0320 ordered_query3714 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 55 52 29 55 3 0 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0323 ordered_query3513 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 52 55 4 55 3 4 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1995 ordered_query3689 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 55 52 4 81 2 6 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1998 ordered_query3488 mixed_map081
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0287_2266 :
    rowColumnCheck integerGrams directData pair0287 2266 = true :=
  row_decoded_column integerGrams directData pair0287 pair2266 2266 pair_query2266.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0287 pair2266 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0287 pair2266 4 29 62 65 0 0 0 0 0 pair_query0287.permutations pair_query2266.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0287 pair2266 287 2266 102 2 8 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0287 pair_query2266 holo_map102 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    62 65 29 80 2 9 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0330 ordered_query4384 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 65 62 29 54 3 0 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0333 ordered_query4183 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 62 65 4 54 3 4 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2005 ordered_query4359
    First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 65 62 4 80 2 6 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2008 ordered_query4158 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0288_0034 :
    rowColumnCheck integerGrams directData pair0288 34 = true :=
  row_decoded_column integerGrams directData pair0288 pair0034 34 pair_query0034.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0288 pair0034 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0288 pair0034 4 30 0 34 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0288.permutations
    pair_query0034.permutations (row_hnum_of_cached_queries integerGrams directData pair0288 pair0034 288 34 36 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0288
    pair_query0034 holo_map036 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0 34 30 4 1 10 16 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0268 ordered_query2308 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0416 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    34 0 30 32 1 4 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0302 ordered_query0030 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 0 34 4 32 1 10 14 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query2010 ordered_query2282 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0414 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 34 0 4 4 1 6 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query2044 ordered_query0004 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0240 (by decide +kernel) )) scalar030_05)

theorem coefficient_0288_0288 :
    rowColumnCheck integerGrams directData pair0288 288 = true :=
  row_decoded_column integerGrams directData pair0288 pair0288 288 pair_query0288.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0288 pair0288 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0288
    pair0288 4 30 4 30 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0288.permutations pair_query0288.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0288 pair0288 288 288 36 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0288 pair_query0288 holo_map036 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 30 30 0 0 4 30 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0272
    ordered_query2040 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 30 4 30 36 2 1 1 28 1
    1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0298 ordered_query0298 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 4 30 4 36 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query2014
    ordered_query2014 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 30 4 4 0 0 30 4 67 1
    1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query2040 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2014 (by decide +kernel) )) scalar030_07)

theorem coefficient_0288_0351 :
    rowColumnCheck integerGrams directData pair0288 351 = true :=
  row_decoded_column integerGrams directData pair0288 pair0351 351 pair_query0351.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0288 pair0351 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0288 pair0351 4 30 5 31 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0288.permutations
    pair_query0351.permutations (row_hnum_of_cached_queries integerGrams directData pair0288 pair0351 288 351 36 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0288
    pair_query0351 holo_map036 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 5 31 30 8 1 1 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0273 ordered_query2107 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    31 5 30 44 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0299 ordered_query0365 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 5 31 4 44 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2015
    ordered_query2081 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 31 5 4 8 1 6 11 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2041 ordered_query0339 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0251
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0288_0413 :
    rowColumnCheck integerGrams directData pair0288 413 = true :=
  row_decoded_column integerGrams directData pair0288 pair0413 413 pair_query0413.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0288 pair0413 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0288 pair0413 4 30 6 32 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0288.permutations
    pair_query0413.permutations (row_hnum_of_cached_queries integerGrams directData pair0288 pair0413 288 413 36 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0288
    pair_query0413 holo_map036 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 6 32 30 136 1 1 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0274 ordered_query2174 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    32 6 30 172 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0300 ordered_query0432 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 6 32 4 172 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2016
    ordered_query2148 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 32 6 4 136 1 6 11 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2042 ordered_query0406 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0251
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0288_0474 :
    rowColumnCheck integerGrams directData pair0288 474 = true :=
  row_decoded_column integerGrams directData pair0288 pair0474 474 pair_query0474.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0288 pair0474 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0288 pair0474 4 30 7 33 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0288.permutations
    pair_query0474.permutations (row_hnum_of_cached_queries integerGrams directData pair0288 pair0474 288 474 36 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0288
    pair_query0474 holo_map036 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 7 33 30 128 1 1 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0275 ordered_query2241 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    33 7 30 164 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0301 ordered_query0499 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 7 33 4 164 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2017
    ordered_query2215 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 33 7 4 128 1 6 11 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2043 ordered_query0473 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0251
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0288_0536 :
    rowColumnCheck integerGrams directData pair0288 536 = true :=
  row_decoded_column integerGrams directData pair0288 pair0536 536 pair_query0536.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0288 pair0536 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0288 pair0536 4 30 8 36 0 0 0 0 0 pair_query0288.permutations pair_query0536.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0288 pair0536 288 536 36 2 1 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0288 pair_query0536 holo_map036 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 8 36
    30 64 1 30 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0276 ordered_query2442 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1216 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 36 8 30 100 2 8 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0304 ordered_query0566 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 8 36 4 100 2 10 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2018 ordered_query2416
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 36 8 4 64 1 6 20 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query2046 ordered_query0540 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0288_0761 :
    rowColumnCheck integerGrams directData pair0288 761 = true :=
  row_decoded_column integerGrams directData pair0288 pair0761 761 pair_query0761.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0288 pair0761 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0288 pair0761 4 30 12 35 0 0 0 0 0 pair_query0288.permutations pair_query0761.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0288 pair0761 288 761 36 2 1 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0288 pair_query0761 holo_map036 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 12 35
    30 68 1 20 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0280 ordered_query2375 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0816 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 35 12 30 96 2 9 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0303 ordered_query0834 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 12 35 4 96 2 10 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2022 ordered_query2349
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 35 12 4 68 1 6 30 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query2045 ordered_query0808 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0270 (by decide +kernel) )) scalar065_10)

theorem coefficient_0288_0963 :
    rowColumnCheck integerGrams directData pair0288 963 = true :=
  row_decoded_column integerGrams directData pair0288 pair0963 963 pair_query0963.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0288 pair0963 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0288 pair0963 4 30 16 27 0 0 0 0 0 pair_query0288.permutations pair_query0963.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0288 pair0963 288 963 36 2 1 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0288 pair_query0963 holo_map036 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    16 27 30 6 2 1 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0284 ordered_query1839 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 27 16 30 34 1 4 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0295 ordered_query1102 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 16 27 4 34 1 30 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2026 ordered_query1813
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 27 16 4 6 2 24 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2037 ordered_query1076 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) )) scalar065_10)

theorem coefficient_0288_1153 :
    rowColumnCheck integerGrams directData pair0288 1153 = true :=
  row_decoded_column integerGrams directData pair0288 pair1153 1153 pair_query1153.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0288 pair1153 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0288 pair1153 4 30 20 23 0 0 0 0 0 pair_query0288.permutations pair_query1153.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0288 pair1153 288 1153 36 2 1 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0288 pair_query1153 holo_map036 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    20 23 30 2 1 4 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0288 ordered_query1571 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0180 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 23 20 30 38 2 1 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0291 ordered_query1370 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 20 23 4 38 2 24 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2030 ordered_query1545 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 23 20 4 2 1 30 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2033 ordered_query1344
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1214 (by decide +kernel) )) scalar065_10)

theorem coefficient_0288_1205 :
    rowColumnCheck integerGrams directData pair0288 1205 = true :=
  row_decoded_column integerGrams directData pair0288 pair1205 1205 pair_query1205.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0288 pair1205 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0288 pair1205 4 30 21 29 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0288.permutations
    pair_query1205.permutations (row_hnum_of_cached_queries integerGrams directData pair0288 pair1205 288 1205 36 2 1 13 14 1 (-1) (-48757056057902854962638029692) 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0288
    pair_query1205 holo_map036 holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 21 29 30 66 2 9 21 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0289 ordered_query1973 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    29 21 30 102 2 8 21 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0297 ordered_query1437 mixed_map102 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 21 29 4 102 2 24 19 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query2031 ordered_query1947 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    29 21 4 66 2 24 18 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query2039 ordered_query1411 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0690 (by decide +kernel) )) scalar056_12)

theorem coefficient_0288_1249 :
    rowColumnCheck integerGrams directData pair0288 1249 = true :=
  row_decoded_column integerGrams directData pair0288 pair1249 1249 pair_query1249.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0288 pair1249 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0288
    pair1249 4 30 22 28 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0288.permutations pair_query1249.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0288 pair1249 288 1249 36 2 1 12 14 1 (-1) 48757056057902854962638029692 (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0288 pair_query1249 holo_map036
    holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 22 28 30 70 2 8 21 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0290 ordered_query1906 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 28 22 30 98 2 9 21 28 (-1)
    (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0296 ordered_query1504 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0273
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 22 28 4 98 2 24 18 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2032 ordered_query1880
    mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 28 22 4 70 2 24 19 28 1 (-1) (-36054716399599463140659507423)
    36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2038 ordered_query1478 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691 (by decide +kernel) )) scalar056_00)

theorem coefficient_0288_1932 :
    rowColumnCheck integerGrams directData pair0288 1932 = true :=
  row_decoded_column integerGrams directData pair0288 pair1932 1932 pair_query1932.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0288 pair1932 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0288 pair1932 4 30 41 46 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0288.permutations
    pair_query1932.permutations (row_hnum_of_cached_queries integerGrams directData pair0288 pair1932 288 1932 36 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0288
    pair_query1932 holo_map036 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 41 46 30 1 1 4 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0309 ordered_query3112 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0179 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 46 41 30 37 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0314 ordered_query2777 First066Data.first066_mixed_map037
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 41 46 4 37 3 1 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2051 ordered_query3086 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 46 41 4 1 1 9 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2056 ordered_query2751 First066Data.first066_mixed_map001
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0374 (by decide +kernel) )) scalar063_03)

theorem coefficient_0288_2147 :
    rowColumnCheck integerGrams directData pair0288 2147 = true :=
  row_decoded_column integerGrams directData pair0288 pair2147 2147 pair_query2147.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0288 pair2147 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0288 pair2147 4 30 51 56 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0288.permutations
    pair_query2147.permutations (row_hnum_of_cached_queries integerGrams directData pair0288 pair2147 288 2147 36 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0288
    pair_query2147 holo_map036 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 51 56 30 17 1 4 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0319 ordered_query3782 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0179 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 56 51 30 53 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0324 ordered_query3447 First066Data.first066_mixed_map053
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 51 56 4 53 3 1 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2061 ordered_query3756 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 56 51 4 17 1 9 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2066 ordered_query3421 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0374 (by decide +kernel) )) scalar063_03)

theorem coefficient_0288_2262 :
    rowColumnCheck integerGrams directData pair0288 2262 = true :=
  row_decoded_column integerGrams directData pair0288 pair2262 2262 pair_query2262.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0288 pair2262 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0288 pair2262 4 30 61 66 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0288.permutations
    pair_query2262.permutations (row_hnum_of_cached_queries integerGrams directData pair0288 pair2262 288 2262 36 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0288
    pair_query2262 holo_map036 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 61 66 30 16 1 4 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0329 ordered_query4452 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0179 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 66 61 30 52 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0334 ordered_query4117 First066Data.first066_mixed_map052
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 61 66 4 52 3 1 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2071 ordered_query4426 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 66 61 4 16 1 9 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2076 ordered_query4091 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0374 (by decide +kernel) )) scalar063_03)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
