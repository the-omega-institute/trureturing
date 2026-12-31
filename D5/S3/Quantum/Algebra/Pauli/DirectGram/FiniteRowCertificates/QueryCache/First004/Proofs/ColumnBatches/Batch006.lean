/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch006
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch006.coefficient_0289_0100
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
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

theorem coefficient_0289_0100 :
    rowColumnCheck integerGrams directData pair0289 100 = true :=
  row_decoded_column integerGrams directData pair0289 pair0100 100 pair_query0100.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0289 pair0100 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0289
    pair0100 4 31 1 34 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0289.permutations pair_query0100.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0289 pair0100 289 100 44 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0289 pair_query0100 holo_map044
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 1 34 31 12 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0269 ordered_query2309 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 34 1 31 32 1 4 1 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0302 ordered_query0098 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 1 34 4 32 1 11 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2078
    ordered_query2282 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0454 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 34 1 4 12 2 4 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2111 ordered_query0071 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0113
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0289_0289 :
    rowColumnCheck integerGrams directData pair0289 289 = true :=
  row_decoded_column integerGrams directData pair0289 pair0289 289 pair_query0289.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0289 pair0289 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0289 pair0289 4 31 4 31 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0289.permutations
    pair_query0289.permutations (row_hnum_of_cached_queries integerGrams directData pair0289 pair0289 289 289 44 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0289
    pair_query0289 holo_map044 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 31 31 0 0 4 31 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query2108 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0299 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 31 4 31 44 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0299 ordered_query0299 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 4 31 4 44 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2081 ordered_query2081 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    31 4 4 0 0 31 4 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2108 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2081 (by decide +kernel) )) scalar030_06)

theorem coefficient_0289_0350 :
    rowColumnCheck integerGrams directData pair0289 350 = true :=
  row_decoded_column integerGrams directData pair0289 pair0350 350 pair_query0350.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0289 pair0350 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0289
    pair0350 4 31 5 30 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0289.permutations pair_query0350.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0289 pair0350 289 350 44 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0289 pair_query0350 holo_map044
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 5 30 31 8 1 1 6 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0273
    ordered_query2041 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 30 5 31 36 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0298 ordered_query0366 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 5 30 4 36 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2082
    ordered_query2014 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 30 5 4 8 1 16 11 40 1
    1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2107 ordered_query0339 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0651
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0289_0414 :
    rowColumnCheck integerGrams directData pair0289 414 = true :=
  row_decoded_column integerGrams directData pair0289 pair0414 414 pair_query0414.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0289 pair0414 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0289 pair0414 4 31 6 33 0 0 0 0 0 pair_query0289.permutations pair_query0414.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0289 pair0414 289 414 44 3 1 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0289 pair_query0414 holo_map044 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 6 33
    31 136 1 1 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0274 ordered_query2242 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0076 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 33 6 31 164 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0301 ordered_query0433 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 6 33 4 164 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2083 ordered_query2215 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 33 6 4 136 1 26 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2110 ordered_query0406 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1051 (by decide +kernel) )) scalar065_10)

theorem coefficient_0289_0473 :
    rowColumnCheck integerGrams directData pair0289 473 = true :=
  row_decoded_column integerGrams directData pair0289 pair0473 473 pair_query0473.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0289 pair0473 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0289 pair0473 4 31 7 32 0 0 0 0 0 pair_query0289.permutations pair_query0473.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0289 pair0473 289 473 44 3 1 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0289 pair_query0473 holo_map044 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 7 32
    31 128 1 1 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0275 ordered_query2175 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0066 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 32 7 31 172 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0300 ordered_query0500 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 7 32 4 172 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2084 ordered_query2148 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 32 7 4 128 1 36 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2109 ordered_query0473 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1451 (by decide +kernel) )) scalar065_10)

theorem coefficient_0289_0594 :
    rowColumnCheck integerGrams directData pair0289 594 = true :=
  row_decoded_column integerGrams directData pair0289 pair0594 594 pair_query0594.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0289 pair0594 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0289 pair0594 4 31 9 36 0 0 0 0 0 pair_query0289.permutations pair_query0594.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0289 pair0594 289 594 44 3 1 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0289 pair_query0594 holo_map044 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 9 36
    31 72 2 24 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0277 ordered_query2443 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 36 9 31 100 2 8 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0304 ordered_query0634 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 9 36 4 100 2 11 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2086 ordered_query2416
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 36 9 4 72 2 4 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2113 ordered_query0607 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0133 (by decide +kernel) )) scalar065_10)

theorem coefficient_0289_0815 :
    rowColumnCheck integerGrams directData pair0289 815 = true :=
  row_decoded_column integerGrams directData pair0289 pair0815 815 pair_query0815.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0289 pair0815 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0289 pair0815 4 31 13 35 0 0 0 0 0 pair_query0289.permutations pair_query0815.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0289 pair0815 289 815 44 3 1 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0289 pair_query0815 holo_map044 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 13 35
    31 76 2 20 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0281 ordered_query2376 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 35 13 31 96 2 9 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0303 ordered_query0902 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 13 35 4 96 2 11 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2090 ordered_query2349
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 35 13 4 76 2 4 25 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2112 ordered_query0875 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) )) scalar065_10)

theorem coefficient_0289_1013 :
    rowColumnCheck integerGrams directData pair0289 1013 = true :=
  row_decoded_column integerGrams directData pair0289 pair1013 1013 pair_query1013.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0289 pair1013 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0289 pair1013 4 31 17 27 0 0 0 0 0 pair_query0289.permutations pair_query1013.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0289 pair1013 289 1013 44 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0289 pair_query1013 holo_map044 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 17
    27 31 14 3 1 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0285 ordered_query1840 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 27 17 31 34 1 4 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0295 ordered_query1170 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 17 27 4 34 1 31 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2094 ordered_query1813 First066Data.first066_mixed_map034
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 27 17 4 14 3 16 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2104
    ordered_query1143 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) )) scalar065_10)

theorem coefficient_0289_1154 :
    rowColumnCheck integerGrams directData pair0289 1154 = true :=
  row_decoded_column integerGrams directData pair0289 pair1154 1154 pair_query1154.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0289 pair1154 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0289 pair1154 4 31 20 24 0 0 0 0 0 pair_query0289.permutations pair_query1154.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0289 pair1154 289 1154 44 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0289 pair_query1154 holo_map044 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 20
    24 31 2 1 4 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0288 ordered_query1639 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0181 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 24 20 31 46 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0292 ordered_query1371 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 20 24 4 46 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2097 ordered_query1612 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 24 20 4 2 1 31 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2101 ordered_query1344
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1254 (by decide +kernel) )) scalar065_10)

theorem coefficient_0290_0165 :
    rowColumnCheck integerGrams directData pair0290 165 = true :=
  row_decoded_column integerGrams directData pair0290 pair0165 165 pair_query0165.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0290 pair0165 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0290
    pair0165 4 32 2 34 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0290.permutations pair_query0165.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0290 pair0165 290 165 172 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0290 pair_query0165 holo_map172
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 2 34 32 140 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0270 ordered_query2310 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 34 2 32 32 1 4 2 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0302 ordered_query0166 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 2 34 4 32 1 12 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2146
    ordered_query2282 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 34 2 4 140 2 4 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2178 ordered_query0138 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0113
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0290_0290 :
    rowColumnCheck integerGrams directData pair0290 290 = true :=
  row_decoded_column integerGrams directData pair0290 pair0290 290 pair_query0290.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0290 pair0290 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0290 pair0290 4 32 4 32 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0290.permutations
    pair_query0290.permutations (row_hnum_of_cached_queries integerGrams directData pair0290 pair0290 290 290 172 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0290
    pair_query0290 holo_map172 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 32 32 0 0 4 32 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query2176 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0300 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 32 4 32 172 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0300 ordered_query0300 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 4 32 4 172 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2148 ordered_query2148 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    32 4 4 0 0 32 4 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2176 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2148 (by decide +kernel) )) scalar030_06)

theorem coefficient_0290_0353 :
    rowColumnCheck integerGrams directData pair0290 353 = true :=
  row_decoded_column integerGrams directData pair0290 pair0353 353 pair_query0353.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0290 pair0353 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0290 pair0353 4 32 5 33 0 0 0 0 0 pair_query0290.permutations pair_query0353.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0290 pair0353 290 353 172 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0290 pair_query0353 holo_map172 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 5
    33 32 8 1 1 36 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0273 ordered_query2243 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0076 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 33 5 32 164 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0301 ordered_query0367 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0022
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 5 33 4 164 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2149 ordered_query2215 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 33 5 4 8 1 26 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2177 ordered_query0339 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1051 (by decide +kernel) )) scalar065_10)

theorem coefficient_0290_0411 :
    rowColumnCheck integerGrams directData pair0290 411 = true :=
  row_decoded_column integerGrams directData pair0290 pair0411 411 pair_query0411.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0290 pair0411 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0290
    pair0411 4 32 6 30 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0290.permutations pair_query0411.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0290 pair0411 290 411 172 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0290 pair_query0411 holo_map172
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 6 30 32 136 1 1 6 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0274 ordered_query2042 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 30 6 32 36 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0298 ordered_query0434 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 6 30 4 36 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2150
    ordered_query2014 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 30 6 4 136 1 16 11 40
    1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2174 ordered_query0406 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0651
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0290_0472 :
    rowColumnCheck integerGrams directData pair0290 472 = true :=
  row_decoded_column integerGrams directData pair0290 pair0472 472 pair_query0472.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0290 pair0472 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0290 pair0472 4 32 7 31 0 0 0 0 0 pair_query0290.permutations pair_query0472.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0290 pair0472 290 472 172 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0290 pair_query0472 holo_map172 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 7
    31 32 128 1 1 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0275 ordered_query2109 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0076 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 31 7 32 44 3 1 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0299 ordered_query0501 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 7 31 4 44 3 9 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2151 ordered_query2081 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 31 7 4 128 1 26 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2175 ordered_query0473 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1051 (by decide +kernel) )) scalar065_10)

theorem coefficient_0290_0651 :
    rowColumnCheck integerGrams directData pair0290 651 = true :=
  row_decoded_column integerGrams directData pair0290 pair0651 651 pair_query0651.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0290 pair0651 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0290 pair0651 4 32 10 36 0 0 0 0 0 pair_query0290.permutations pair_query0651.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0290 pair0651 290 651 172 3 1 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0290 pair_query0651 holo_map172 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 10 36
    32 200 2 24 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0278 ordered_query2444 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 36 10 32 100 2 8 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0304 ordered_query0702 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 10 36 4 100 2 12 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2154 ordered_query2416
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 36 10 4 200 2 4 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2180 ordered_query0674 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0133 (by decide +kernel) )) scalar065_10)

theorem coefficient_0290_0868 :
    rowColumnCheck integerGrams directData pair0290 868 = true :=
  row_decoded_column integerGrams directData pair0290 pair0868 868 pair_query0868.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0290 pair0868 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0290 pair0868 4 32 14 35 0 0 0 0 0 pair_query0290.permutations pair_query0868.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0290 pair0868 290 868 172 3 1 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0290 pair_query0868 holo_map172 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 14 35
    32 204 2 20 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0282 ordered_query2377 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 35 14 32 96 2 9 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0303 ordered_query0970 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 14 35 4 96 2 12 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2158 ordered_query2349
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 35 14 4 204 2 4 25 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2179 ordered_query0942 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) )) scalar065_10)

theorem coefficient_0290_1062 :
    rowColumnCheck integerGrams directData pair0290 1062 = true :=
  row_decoded_column integerGrams directData pair0290 pair1062 1062 pair_query1062.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0290 pair1062 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0290 pair1062 4 32 18 27 0 0 0 0 0 pair_query0290.permutations pair_query1062.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0290 pair1062 290 1062 172 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0290 pair_query1062 holo_map172 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    18 27 32 142 3 1 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0286 ordered_query1841 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0033 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 27 18 32 34 1 4 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0295 ordered_query1238 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 18 27 4 34 1 32 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2162 ordered_query1813
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 27 18 4 142 3 16 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2171 ordered_query1210 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) )) scalar065_10)

theorem coefficient_0290_1155 :
    rowColumnCheck integerGrams directData pair0290 1155 = true :=
  row_decoded_column integerGrams directData pair0290 pair1155 1155 pair_query1155.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0290 pair1155 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0290 pair1155 4 32 20 25 0 0 0 0 0 pair_query0290.permutations pair_query1155.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0290 pair1155 290 1155 172 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0290 pair_query1155 holo_map172 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    20 25 32 2 1 4 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0288 ordered_query1707 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0182 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 25 20 32 174 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0293 ordered_query1372 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 20 25 4 174 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2164 ordered_query1679 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 25 20 4 2 1 32 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2169 ordered_query1344
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1294 (by decide +kernel) )) scalar065_10)

theorem coefficient_0291_0229 :
    rowColumnCheck integerGrams directData pair0291 229 = true :=
  row_decoded_column integerGrams directData pair0291 pair0229 229 pair_query0229.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0291 pair0229 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0291
    pair0229 4 33 3 34 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0291.permutations pair_query0229.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0291 pair0229 291 229 164 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0291 pair_query0229 holo_map164
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 3 34 33 132 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0271 ordered_query2311 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 34 3 33 32 1 4 3 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0302 ordered_query0234 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 3 34 4 32 1 13 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2214
    ordered_query2282 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0534 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 34 3 4 132 2 4 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2245 ordered_query0205 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0113
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0291_0291 :
    rowColumnCheck integerGrams directData pair0291 291 = true :=
  row_decoded_column integerGrams directData pair0291 pair0291 291 pair_query0291.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0291 pair0291 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0291 pair0291 4 33 4 33 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0291.permutations
    pair_query0291.permutations (row_hnum_of_cached_queries integerGrams directData pair0291 pair0291 291 291 164 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0291
    pair_query0291 holo_map164 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 33 33 0 0 4 33 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query2244 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0301 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 33 4 33 164 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0301 ordered_query0301 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 4 33 4 164 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2215 ordered_query2215 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33
    33 4 4 0 0 33 4 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2244 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2215 (by decide +kernel) )) scalar030_06)

theorem coefficient_0291_0352 :
    rowColumnCheck integerGrams directData pair0291 352 = true :=
  row_decoded_column integerGrams directData pair0291 pair0352 352 pair_query0352.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0291 pair0352 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0291 pair0352 4 33 5 32 0 0 0 0 0 pair_query0291.permutations pair_query0352.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0291 pair0352 291 352 164 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0291 pair_query0352 holo_map164 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 5
    32 33 8 1 1 26 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0273 ordered_query2177 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0066 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 32 5 33 172 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0300 ordered_query0368 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0021
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 5 32 4 172 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2216 ordered_query2148 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 32 5 4 8 1 36 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2243 ordered_query0339 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1451 (by decide +kernel) )) scalar065_10)

theorem coefficient_0291_0412 :
    rowColumnCheck integerGrams directData pair0291 412 = true :=
  row_decoded_column integerGrams directData pair0291 pair0412 412 pair_query0412.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0291 pair0412 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0291 pair0412 4 33 6 31 0 0 0 0 0 pair_query0291.permutations pair_query0412.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0291 pair0412 291 412 164 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0291 pair_query0412 holo_map164 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 6
    31 33 136 1 1 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0274 ordered_query2110 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0066 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 31 6 33 44 3 1 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0299 ordered_query0435 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 6 31 4 44 3 10 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2217 ordered_query2081 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 31 6 4 136 1 36 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2242 ordered_query0406 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1451 (by decide +kernel) )) scalar065_10)

theorem coefficient_0291_0471 :
    rowColumnCheck integerGrams directData pair0291 471 = true :=
  row_decoded_column integerGrams directData pair0291 pair0471 471 pair_query0471.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0291 pair0471 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0291
    pair0471 4 33 7 30 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0291.permutations pair_query0471.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0291 pair0471 291 471 164 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0291 pair_query0471 holo_map164
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 7 30 33 128 1 1 6 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0275 ordered_query2043 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 30 7 33 36 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0298 ordered_query0502 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 7 30 4 36 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2218
    ordered_query2014 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 30 7 4 128 1 16 11 40
    1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2241 ordered_query0473 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0651
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0291_0707 :
    rowColumnCheck integerGrams directData pair0291 707 = true :=
  row_decoded_column integerGrams directData pair0291 pair0707 707 pair_query0707.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0291 pair0707 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0291 pair0707 4 33 11 36 0 0 0 0 0 pair_query0291.permutations pair_query0707.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0291 pair0707 291 707 164 3 1 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0291 pair_query0707 holo_map164 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 11 36
    33 192 2 24 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0279 ordered_query2445 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 36 11 33 100 2 8 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0304 ordered_query0770 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 11 36 4 100 2 13 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2222 ordered_query2416
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 36 11 4 192 2 4 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2247 ordered_query0741 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0133 (by decide +kernel) )) scalar065_10)

theorem coefficient_0291_0920 :
    rowColumnCheck integerGrams directData pair0291 920 = true :=
  row_decoded_column integerGrams directData pair0291 pair0920 920 pair_query0920.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0291 pair0920 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0291 pair0920 4 33 15 35 0 0 0 0 0 pair_query0291.permutations pair_query0920.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0291 pair0920 291 920 164 3 1 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0291 pair_query0920 holo_map164 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 15 35
    33 196 2 20 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0283 ordered_query2378 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 35 15 33 96 2 9 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0303 ordered_query1038 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 15 35 4 96 2 13 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2226 ordered_query2349
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 35 15 4 196 2 4 25 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2246 ordered_query1009 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) )) scalar065_10)

theorem coefficient_0291_1110 :
    rowColumnCheck integerGrams directData pair0291 1110 = true :=
  row_decoded_column integerGrams directData pair0291 pair1110 1110 pair_query1110.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0291 pair1110 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0291 pair1110 4 33 19 27 0 0 0 0 0 pair_query0291.permutations pair_query1110.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0291 pair1110 291 1110 164 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0291 pair_query1110 holo_map164 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    19 27 33 134 3 1 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0287 ordered_query1842 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0033 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 27 19 33 34 1 4 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0295 ordered_query1306 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 19 27 4 34 1 33 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2230 ordered_query1813
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1334 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 27 19 4 134 3 16 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2238 ordered_query1277 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) )) scalar065_10)

theorem coefficient_0291_1156 :
    rowColumnCheck integerGrams directData pair0291 1156 = true :=
  row_decoded_column integerGrams directData pair0291 pair1156 1156 pair_query1156.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0291 pair1156 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0291 pair1156 4 33 20 26 0 0 0 0 0 pair_query0291.permutations pair_query1156.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0291 pair1156 291 1156 164 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0291 pair_query1156 holo_map164 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    20 26 33 2 1 4 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0288 ordered_query1775 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0183 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 26 20 33 166 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0294 ordered_query1373 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 20 26 4 166 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2231 ordered_query1746 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 26 20 4 2 1 33 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2237 ordered_query1344
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1334 (by decide +kernel) )) scalar065_10)

theorem coefficient_0292_0030 :
    rowColumnCheck integerGrams directData pair0292 30 = true :=
  row_decoded_column integerGrams directData pair0292 pair0030 30 pair_query0030.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair0030 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0292 pair0030 4 34 0 30 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0292.permutations
    pair_query0030.permutations (row_hnum_of_cached_queries integerGrams directData pair0292 pair0030 292 30 32 1 4 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0292
    pair_query0030 holo_map032 holo_dim1 holo_nums1 entry_holo1_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0 30 34 4 1 10 6 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0268 ordered_query2044 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0406 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    30 0 34 36 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0298 ordered_query0034 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 0 30 4 36 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540)
    IntegerQuarticData.mixed2 ordered_query2278 ordered_query2014 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 34 30 0 4 4 1 16 0 40 1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query2308 ordered_query0004 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0640 (by decide +kernel) )) scalar057_05)

theorem coefficient_0292_0097 :
    rowColumnCheck integerGrams directData pair0292 97 = true :=
  row_decoded_column integerGrams directData pair0292 pair0097 97 pair_query0097.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair0097 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0292
    pair0097 4 34 1 31 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0292.permutations pair_query0097.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0292 pair0097 292 97 32 1 4 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0292 pair_query0097 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 1 31 34 12 2 10 4 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0269 ordered_query2111 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 31 1 34 44 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0299 ordered_query0101 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 34 1 31 4 44 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2279 ordered_query2081 mixed_map044
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 31 1 4 12 2 13 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2309 ordered_query0071 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0365 (by decide +kernel) )) scalar057_04)

theorem coefficient_0292_0163 :
    rowColumnCheck integerGrams directData pair0292 163 = true :=
  row_decoded_column integerGrams directData pair0292 pair0163 163 pair_query0163.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair0163 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0292
    pair0163 4 34 2 32 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0292.permutations pair_query0163.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0292 pair0163 292 163 32 1 4 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0292 pair_query0163 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 2 32 34 140 2 10 4 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0270 ordered_query2178 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 32 2 34 172 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0300 ordered_query0168 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 34 2 32 4 172 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2280 ordered_query2148 mixed_map172
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 32 2 4 140 2 13 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2310 ordered_query0138 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0365 (by decide +kernel) )) scalar057_04)

theorem coefficient_0292_0228 :
    rowColumnCheck integerGrams directData pair0292 228 = true :=
  row_decoded_column integerGrams directData pair0292 pair0228 228 pair_query0228.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair0228 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0292
    pair0228 4 34 3 33 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0292.permutations pair_query0228.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0292 pair0228 292 228 32 1 4 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0292 pair_query0228 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 3 33 34 132 2 10 4 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0271 ordered_query2245 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 33 3 34 164 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0301 ordered_query0235 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 34 3 33 4 164 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2281 ordered_query2215 mixed_map164
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 33 3 4 132 2 13 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2311 ordered_query0205 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0365 (by decide +kernel) )) scalar057_04)

theorem coefficient_0292_0292 :
    rowColumnCheck integerGrams directData pair0292 292 = true :=
  row_decoded_column integerGrams directData pair0292 pair0292 292 pair_query0292.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair0292 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0292 pair0292 4 34 4 34 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0292.permutations
    pair_query0292.permutations (row_hnum_of_cached_queries integerGrams directData pair0292 pair0292 292 292 32 1 4 4 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0292
    pair_query0292 holo_map032 holo_dim1 holo_nums1 entry_holo1_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 34 34 0 0 4 34 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query2312 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0302 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 34 4 34 32 1 4 4 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0302 ordered_query0302 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 4 34 4 32 1 14 14 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query2282 ordered_query2282 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0574 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 34 34 4 4 0 0 34 4 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query2312 ordered_query0272
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2282 (by decide +kernel) )) scalar057_06)

theorem coefficient_0292_0535 :
    rowColumnCheck integerGrams directData pair0292 535 = true :=
  row_decoded_column integerGrams directData pair0292 pair0535 535 pair_query0535.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair0535 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0292 pair0535 4 34 8 35 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0292.permutations
    pair_query0535.permutations (row_hnum_of_cached_queries integerGrams directData pair0292 pair0535 292 535 32 1 4 5 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0292
    pair_query0535 holo_map032 holo_dim1 holo_nums1 entry_holo1_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 8 35 34 64 1 30 26 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0276 ordered_query2379 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1226 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 35 8 34 96 2 9 8 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0303 ordered_query0570
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 8 35 4 96 2 19 18 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query2286 ordered_query2349 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0550 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 35 8 4 64 1 36 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2313
    ordered_query0540 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1460 (by decide +kernel) )) scalar057_01)

theorem coefficient_0292_0762 :
    rowColumnCheck integerGrams directData pair0292 762 = true :=
  row_decoded_column integerGrams directData pair0292 pair0762 762 pair_query0762.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair0762 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0292 pair0762 4 34 12 36 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0292.permutations
    pair_query0762.permutations (row_hnum_of_cached_queries integerGrams directData pair0292 pair0762 292 762 32 1 4 6 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0292
    pair_query0762 holo_map032 holo_dim1 holo_nums1 entry_holo1_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 12 36 34 68 1 20 36 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0280 ordered_query2446 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0836 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 36 12 34 100 2 8 9 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0304 ordered_query0838
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 12 36 4 100 2 18 19 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query2290 ordered_query2416 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0523 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 36 12 4 68 1 26 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2314
    ordered_query0808 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1070 (by decide +kernel) )) scalar057_01)

theorem coefficient_0292_0959 :
    rowColumnCheck integerGrams directData pair0292 959 = true :=
  row_decoded_column integerGrams directData pair0292 pair0959 959 pair_query0959.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair0959 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0292 pair0959 4 34 16 23 0 0 0 0 0 pair_query0292.permutations pair_query0959.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0292 pair0959 292 959 32 1 4 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0292 pair_query0959 holo_map032 holo_dim1 holo_nums1 entry_holo1_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    16 23 34 6 2 1 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0284 ordered_query1575 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 23 16 34 38 2 1 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0291 ordered_query1106 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 16 23 4 38 2 25 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2294 ordered_query1545 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 23 16 4 6 2 25 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2301 ordered_query1076 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) )) scalar065_10)

theorem coefficient_0292_1010 :
    rowColumnCheck integerGrams directData pair0292 1010 = true :=
  row_decoded_column integerGrams directData pair0292 pair1010 1010 pair_query1010.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair1010 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0292 pair1010 4 34 17 24 0 0 0 0 0 pair_query0292.permutations pair_query1010.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0292 pair1010 292 1010 32 1 4 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0292 pair_query1010 holo_map032 holo_dim1 holo_nums1 entry_holo1_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    17 24 34 14 3 1 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0285 ordered_query1642 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0032 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 24 17 34 46 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0292 ordered_query1173 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 17 24 4 46 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2295 ordered_query1612 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 24 17 4 14 3 17 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2302 ordered_query1143 mixed_map014
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) )) scalar065_10)

theorem coefficient_0292_1060 :
    rowColumnCheck integerGrams directData pair0292 1060 = true :=
  row_decoded_column integerGrams directData pair0292 pair1060 1060 pair_query1060.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair1060 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0292 pair1060 4 34 18 25 0 0 0 0 0 pair_query0292.permutations pair_query1060.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0292 pair1060 292 1060 32 1 4 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0292 pair_query1060 holo_map032 holo_dim1 holo_nums1 entry_holo1_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    18 25 34 142 3 1 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0286 ordered_query1709 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0032 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 25 18 34 174 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0293 ordered_query1240 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 18 25 4 174 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2296 ordered_query1679 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 25 18 4 142 3 17 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2303 ordered_query1210 mixed_map142
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) )) scalar065_10)

theorem coefficient_0292_1109 :
    rowColumnCheck integerGrams directData pair0292 1109 = true :=
  row_decoded_column integerGrams directData pair0292 pair1109 1109 pair_query1109.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair1109 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0292 pair1109 4 34 19 26 0 0 0 0 0 pair_query0292.permutations pair_query1109.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0292 pair1109 292 1109 32 1 4 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0292 pair_query1109 holo_map032 holo_dim1 holo_nums1 entry_holo1_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    19 26 34 134 3 1 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0287 ordered_query1776 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0032 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 26 19 34 166 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0294 ordered_query1307 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 19 26 4 166 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2297 ordered_query1746 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 26 19 4 134 3 17 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2304 ordered_query1277 mixed_map134
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) )) scalar065_10)

theorem coefficient_0292_1157 :
    rowColumnCheck integerGrams directData pair0292 1157 = true :=
  row_decoded_column integerGrams directData pair0292 pair1157 1157 pair_query1157.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair1157 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0292 pair1157 4 34 20 27 0 0 0 0 0 pair_query0292.permutations pair_query1157.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0292 pair1157 292 1157 32 1 4 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0292 pair_query1157 holo_map032 holo_dim1 holo_nums1 entry_holo1_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    20 27 34 2 1 4 24 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0288 ordered_query1843 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0184 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 27 20 34 34 1 4 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0295 ordered_query1374 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 20 27 4 34 1 34 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2298 ordered_query1813
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 27 20 4 2 1 34 14 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2305 ordered_query1344 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1374 (by decide +kernel) )) scalar065_10)

theorem coefficient_0292_1204 :
    rowColumnCheck integerGrams directData pair0292 1204 = true :=
  row_decoded_column integerGrams directData pair0292 pair1204 1204 pair_query1204.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair1204 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0292 pair1204 4 34 21 28 0 0 0 0 0 pair_query0292.permutations pair_query1204.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0292 pair1204 292 1204 32 1 4 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0292 pair_query1204 holo_map032 holo_dim1 holo_nums1 entry_holo1_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    21 28 34 66 2 9 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0289 ordered_query1910 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0274 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 28 21 34 98 2 9 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0296 ordered_query1441 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 21 28 4 98 2 27 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2299 ordered_query1880 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 28 21 4 66 2 27 18 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2306 ordered_query1411
    mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) )) scalar065_10)

theorem coefficient_0292_1250 :
    rowColumnCheck integerGrams directData pair0292 1250 = true :=
  row_decoded_column integerGrams directData pair0292 pair1250 1250 pair_query1250.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair1250 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0292 pair1250 4 34 22 29 0 0 0 0 0 pair_query0292.permutations pair_query1250.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0292 pair1250 292 1250 32 1 4 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0292 pair_query1250 holo_map032 holo_dim1 holo_nums1 entry_holo1_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    22 29 34 70 2 8 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0290 ordered_query1977 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0247 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 29 22 34 102 2 8 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0297 ordered_query1508 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 22 29 4 102 2 26 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2300 ordered_query1947 mixed_map102 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 29 22 4 70 2 26 19 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2307 ordered_query1478
    mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) )) scalar065_10)

theorem coefficient_0292_1822 :
    rowColumnCheck integerGrams directData pair0292 1822 = true :=
  row_decoded_column integerGrams directData pair0292 pair1822 1822 pair_query1822.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair1822 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0292
    pair1822 4 34 37 46 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0292.permutations pair_query1822.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0292 pair1822 292 1822 32 1 4 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0292 pair_query1822 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 37 46 34 5 2 1 16 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0305 ordered_query3116 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 46 37 34 37 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0314 ordered_query2513 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 37 46 4 37 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2315
    ordered_query3086 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 46 37 4 5 2 7 10 28 1
    1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2324 ordered_query2483 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0206
    (by decide +kernel) )) scalar057_04)

theorem coefficient_0292_2003 :
    rowColumnCheck integerGrams directData pair0292 2003 = true :=
  row_decoded_column integerGrams directData pair0292 pair2003 2003 pair_query2003.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair2003 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0292 pair2003 4 34 44 45 0 0 0 0 0 pair_query0292.permutations pair_query2003.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0292 pair2003 292 2003 32 1 4 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0292 pair_query2003 holo_map032 holo_dim1 holo_nums1 entry_holo1_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    44 45 34 7 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0312 ordered_query3049 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 45 44 34 39 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0313 ordered_query2982 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 44 45 4 39 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2322 ordered_query3019 mixed_map039 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 45 44 4 7 3 6 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2323 ordered_query2952 mixed_map007
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0292_2077 :
    rowColumnCheck integerGrams directData pair0292 2077 = true :=
  row_decoded_column integerGrams directData pair0292 pair2077 2077 pair_query2077.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair2077 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0292
    pair2077 4 34 47 56 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0292.permutations pair_query2077.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0292 pair2077 292 2077 32 1 4 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0292 pair_query2077 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 47 56 34 21 2 1 16 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0315 ordered_query3786 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 56 47 34 53 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0324 ordered_query3183 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 47 56 4 53 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2325
    ordered_query3756 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 56 47 4 21 2 7 10 28
    1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2334 ordered_query3153 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0206
    (by decide +kernel) )) scalar057_04)

theorem coefficient_0292_2188 :
    rowColumnCheck integerGrams directData pair0292 2188 = true :=
  row_decoded_column integerGrams directData pair0292 pair2188 2188 pair_query2188.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair2188 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0292 pair2188 4 34 54 55 0 0 0 0 0 pair_query0292.permutations pair_query2188.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0292 pair2188 292 2188 32 1 4 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0292 pair_query2188 holo_map032 holo_dim1 holo_nums1 entry_holo1_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    54 55 34 23 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0322 ordered_query3719 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 55 54 34 55 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0323 ordered_query3652 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 54 55 4 55 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2332 ordered_query3689 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 55 54 4 23 3 6 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2333 ordered_query3622 mixed_map023
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0292_2232 :
    rowColumnCheck integerGrams directData pair0292 2232 = true :=
  row_decoded_column integerGrams directData pair0292 pair2232 2232 pair_query2232.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair2232 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0292
    pair2232 4 34 57 66 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0292.permutations pair_query2232.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0292 pair2232 292 2232 32 1 4 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0292 pair_query2232 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 57 66 34 20 2 1 16 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0325 ordered_query4456 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 66
    57 34 52 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0334 ordered_query3853 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 57 66 4 52 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query2335 ordered_query4426 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 66
    57 4 20 2 7 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2344 ordered_query3823 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0206 (by decide +kernel) )) scalar057_04)

theorem coefficient_0292_2273 :
    rowColumnCheck integerGrams directData pair0292 2273 = true :=
  row_decoded_column integerGrams directData pair0292 pair2273 2273 pair_query2273.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair2273 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0292 pair2273 4 34 64 65 0 0 0 0 0 pair_query0292.permutations pair_query2273.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0292 pair2273 292 2273 32 1 4 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0292 pair_query2273 holo_map032 holo_dim1 holo_nums1 entry_holo1_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    64 65 34 22 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0332 ordered_query4389 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 65 64 34 54 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0333 ordered_query4322 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 64 65 4 54 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2342 ordered_query4359
    First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 65 64 4 22 3 6 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2343 ordered_query4292 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0293_0036 :
    rowColumnCheck integerGrams directData pair0293 36 = true :=
  row_decoded_column integerGrams directData pair0293 pair0036 36 pair_query0036.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0293 pair0036 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0293 pair0036 4 35 0 36 0 0 0 0 0 pair_query0293.permutations pair_query0036.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0293 pair0036 293 36 96 2 9 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0293 pair_query0036 holo_map096 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0
    36 35 4 1 10 36 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0268 ordered_query2447 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0436 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 36 0 35 100 2 8 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0304 ordered_query0035 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 0 36 4 100 2 17 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2345 ordered_query2416 First066Data.first066_mixed_map100
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 36 0 4 4 1 26 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2381
    ordered_query0004 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1040 (by decide +kernel) )) scalar065_10)

theorem coefficient_0293_0293 :
    rowColumnCheck integerGrams directData pair0293 293 = true :=
  row_decoded_column integerGrams directData pair0293 pair0293 293 pair_query0293.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0293 pair0293 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0293 pair0293 4 35 4 35 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0293.permutations
    pair_query0293.permutations (row_hnum_of_cached_queries integerGrams directData pair0293 pair0293 293 293 96 2 9 9 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0293
    pair_query0293 holo_map096 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 35 35 0 0 4 35 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query2380 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0303 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 35 4 35 96 2 9 9 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0303 ordered_query0303 First066Data.first066_mixed_map096
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 4 35 4 96 2 18 18 28 (-1) (-1) 63741653052967504025033587965
    63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query2349 ordered_query2349 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 35 4 4 0 0 35 4 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2380 ordered_query0272
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2349 (by decide +kernel) )) scalar047_03)

theorem coefficient_0293_0534 :
    rowColumnCheck integerGrams directData pair0293 534 = true :=
  row_decoded_column integerGrams directData pair0293 pair0534 534 pair_query0534.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0293 pair0534 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0293 pair0534 4 35 8 34 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0293.permutations
    pair_query0534.permutations (row_hnum_of_cached_queries integerGrams directData pair0293 pair0534 293 534 96 2 9 8 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0293 pair_query0534 holo_map096 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 8 34 35 64 1 30 36 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0276 ordered_query2313 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1236 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 34 8 35 32 1 4 5 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0302 ordered_query0571 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 8 34 4 32 1 15 14 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query2353 ordered_query2282 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0614 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 34 8 4 64 1 26 20 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2379 ordered_query0540 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1060 (by decide +kernel) )) scalar030_02)

theorem coefficient_0293_0756 :
    rowColumnCheck integerGrams directData pair0293 756 = true :=
  row_decoded_column integerGrams directData pair0293 pair0756 756 pair_query0756.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0293 pair0756 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0293 pair0756 4 35 12 30 0 0 0 0 0 pair_query0293.permutations pair_query0756.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0293 pair0756 293 756 96 2 9 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0293 pair_query0756 holo_map096 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 12
    30 35 68 1 20 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0280 ordered_query2045 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0806 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 30 12 35 36 2 1 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0298 ordered_query0839 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 12 30 4 36 2 18 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2357 ordered_query2014
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 30 12 4 68 1 16 30 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query2375 ordered_query0808 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0670 (by decide +kernel) )) scalar065_10)

theorem coefficient_0293_0811 :
    rowColumnCheck integerGrams directData pair0293 811 = true :=
  row_decoded_column integerGrams directData pair0293 pair0811 811 pair_query0811.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0293 pair0811 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0293 pair0811 4 35 13 31 0 0 0 0 0 pair_query0293.permutations pair_query0811.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0293 pair0811 293 811 96 2 9 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0293 pair_query0811 holo_map096 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 13
    31 35 76 2 20 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0281 ordered_query2112 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0564 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 31 13 35 44 3 1 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0299 ordered_query0906 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 13 31 4 44 3 12 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2358 ordered_query2081 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 31 13 4 76 2 13 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2376 ordered_query0875 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) )) scalar065_10)

theorem coefficient_0293_0865 :
    rowColumnCheck integerGrams directData pair0293 865 = true :=
  row_decoded_column integerGrams directData pair0293 pair0865 865 pair_query0865.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0293 pair0865 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0293 pair0865 4 35 14 32 0 0 0 0 0 pair_query0293.permutations pair_query0865.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0293 pair0865 293 865 96 2 9 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0293 pair_query0865 holo_map096 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 14
    32 35 204 2 20 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0282 ordered_query2179 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0564 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 32 14 35 172 3 1 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0300 ordered_query0973 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 14 32 4 172 3 12 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2359 ordered_query2148 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 32 14 4 204 2 13 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2377 ordered_query0942
    mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) )) scalar065_10)

theorem coefficient_0293_0918 :
    rowColumnCheck integerGrams directData pair0293 918 = true :=
  row_decoded_column integerGrams directData pair0293 pair0918 918 pair_query0918.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0293 pair0918 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0293 pair0918 4 35 15 33 0 0 0 0 0 pair_query0293.permutations pair_query0918.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0293 pair0918 293 918 96 2 9 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0293 pair_query0918 holo_map096 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 15
    33 35 196 2 20 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0283 ordered_query2246 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0564 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 33 15 35 164 3 1 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0301 ordered_query1040 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 15 33 4 164 3 12 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2360 ordered_query2215 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 33 15 4 196 2 13 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2378 ordered_query1009
    mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) )) scalar065_10)

theorem coefficient_0293_0965 :
    rowColumnCheck integerGrams directData pair0293 965 = true :=
  row_decoded_column integerGrams directData pair0293 pair0965 965 pair_query0965.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0293 pair0965 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0293
    pair0965 4 35 16 29 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0293.permutations pair_query0965.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0293 pair0965 293 965 96 2 9 11 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0293 pair_query0965
    holo_map096 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 16 29 35 6 2 1 23 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0284 ordered_query1978 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 29 16 35 102 2 8 20 28
    (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0297 ordered_query1107 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0244
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 16 29 4 102 2 25 19 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query2361 ordered_query1947
    mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 29 16 4 6 2 26 10 28 1 1 8754044484232528676503037730
    8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query2374 ordered_query1076 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738 (by decide +kernel) )) scalar047_01)

theorem coefficient_0293_1158 :
    rowColumnCheck integerGrams directData pair0293 1158 = true :=
  row_decoded_column integerGrams directData pair0293 pair1158 1158 pair_query1158.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0293 pair1158 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0293 pair1158 4 35 20 28 0 0 0 0 0 pair_query0293.permutations pair_query1158.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0293 pair1158 293 1158 96 2 9 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0293 pair_query1158 holo_map096 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    20 28 35 2 1 4 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0288 ordered_query1911 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0185 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 28 20 35 98 2 9 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0296 ordered_query1375 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 20 28 4 98 2 26 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2365 ordered_query1880 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 28 20 4 2 1 35 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2373 ordered_query1344
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1414 (by decide +kernel) )) scalar065_10)

theorem coefficient_0293_1203 :
    rowColumnCheck integerGrams directData pair0293 1203 = true :=
  row_decoded_column integerGrams directData pair0293 pair1203 1203 pair_query1203.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0293 pair1203 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0293 pair1203 4 35 21 27 0 0 0 0 0 pair_query0293.permutations pair_query1203.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0293 pair1203 293 1203 96 2 9 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0293 pair_query1203 holo_map096 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    21 27 35 66 2 9 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0289 ordered_query1844 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0275 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 27 21 35 34 1 4 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0295 ordered_query1442 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 21 27 4 34 1 35 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2366 ordered_query1813
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1414 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 27 21 4 66 2 26 18 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2372 ordered_query1411 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) )) scalar065_10)

theorem coefficient_0293_1244 :
    rowColumnCheck integerGrams directData pair0293 1244 = true :=
  row_decoded_column integerGrams directData pair0293 pair1244 1244 pair_query1244.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0293 pair1244 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0293 pair1244 4 35 22 23 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0293.permutations
    pair_query1244.permutations (row_hnum_of_cached_queries integerGrams directData pair0293 pair1244 293 1244 96 2 9 10 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0293
    pair_query1244 holo_map096 holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 22 23 35 70 2 8 20 28 (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165)
    IntegerQuarticData.mixed2 ordered_query0290 ordered_query1576 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    23 22 35 38 2 1 23 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0291 ordered_query1509 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 22 23 4 38 2 26 10 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query2367
    ordered_query1545 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 23 22 4 70 2 25 19 28 1 (-1)
    34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query2368 ordered_query1478 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719
    (by decide +kernel) )) scalar030_00)

theorem coefficient_0293_1981 :
    rowColumnCheck integerGrams directData pair0293 1981 = true :=
  row_decoded_column integerGrams directData pair0293 pair1981 1981 pair_query1981.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0293 pair1981 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0293 pair1981 4 35 43 46 0 0 0 0 0 pair_query0293.permutations pair_query1981.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0293 pair1981 293 1981 96 2 9 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0293 pair_query1981 holo_map096 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    43 46 35 69 2 8 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0311 ordered_query3117 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 46 43 35 37 3 0 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0314 ordered_query2916 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 43 46 4 37 3 3 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2388 ordered_query3086
    First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 46 43 4 69 2 7 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2391 ordered_query2885 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0293_2176 :
    rowColumnCheck integerGrams directData pair0293 2176 = true :=
  row_decoded_column integerGrams directData pair0293 pair2176 2176 pair_query2176.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0293 pair2176 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0293 pair2176 4 35 53 56 0 0 0 0 0 pair_query0293.permutations pair_query2176.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0293 pair2176 293 2176 96 2 9 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0293 pair_query2176 holo_map096 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    53 56 35 85 2 8 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0321 ordered_query3787 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 56 53 35 53 3 0 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0324 ordered_query3586 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 53 56 4 53 3 3 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2398 ordered_query3756
    First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 56 53 4 85 2 7 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2401 ordered_query3555 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0293_2271 :
    rowColumnCheck integerGrams directData pair0293 2271 = true :=
  row_decoded_column integerGrams directData pair0293 pair2271 2271 pair_query2271.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0293 pair2271 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0293 pair2271 4 35 63 66 0 0 0 0 0 pair_query0293.permutations pair_query2271.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0293 pair2271 293 2271 96 2 9 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0293 pair_query2271 holo_map096 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    63 66 35 84 2 8 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0331 ordered_query4457 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 66 63 35 52 3 0 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0334 ordered_query4256 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 63 66 4 52 3 3 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2408 ordered_query4426
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 66 63 4 84 2 7 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2411 ordered_query4225 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0294_0035 :
    rowColumnCheck integerGrams directData pair0294 35 = true :=
  row_decoded_column integerGrams directData pair0294 pair0035 35 pair_query0035.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0294 pair0035 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0294 pair0035 4 36 0 35 0 0 0 0 0 pair_query0294.permutations pair_query0035.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0294 pair0035 294 35 100 2 8 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0294 pair_query0035 holo_map100 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0
    35 36 4 1 10 26 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0268 ordered_query2381 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0426 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 35 0 36 96 2 9 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0303 ordered_query0036 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 0 35 4 96 2 17 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2412 ordered_query2349 First066Data.first066_mixed_map096
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 35 0 4 4 1 36 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2447
    ordered_query0004 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1440 (by decide +kernel) )) scalar065_10)

theorem coefficient_0294_0294 :
    rowColumnCheck integerGrams directData pair0294 294 = true :=
  row_decoded_column integerGrams directData pair0294 pair0294 294 pair_query0294.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0294 pair0294 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0294 pair0294 4 36 4 36 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0294.permutations
    pair_query0294.permutations (row_hnum_of_cached_queries integerGrams directData pair0294 pair0294 294 294 100 2 8 8 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0294
    pair_query0294 holo_map100 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 36 36 0 0 4 36 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query2448 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0304 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 36 4 36 100 2 8 8 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0304 ordered_query0304 First066Data.first066_mixed_map100
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 4 36 4 100 2 19 19 28 (-1) (-1) 63741653052967504025033587965
    63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query2416 ordered_query2416 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 36 36 4 4 0 0 36 4 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2448 ordered_query0272
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2416 (by decide +kernel) )) scalar047_03)

theorem coefficient_0294_0530 :
    rowColumnCheck integerGrams directData pair0294 530 = true :=
  row_decoded_column integerGrams directData pair0294 pair0530 530 pair_query0530.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0294 pair0530 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0294 pair0530 4 36 8 30 0 0 0 0 0 pair_query0294.permutations pair_query0530.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0294 pair0530 294 530 100 2 8 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0294 pair_query0530 holo_map100 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 8
    30 36 64 1 30 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0276 ordered_query2046 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1206 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 30 8 36 36 2 1 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0298 ordered_query0572 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 8 30 4 36 2 19 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2420 ordered_query2014
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 30 8 4 64 1 16 20 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query2442 ordered_query0540 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0660 (by decide +kernel) )) scalar065_10)

theorem coefficient_0294_0589 :
    rowColumnCheck integerGrams directData pair0294 589 = true :=
  row_decoded_column integerGrams directData pair0294 pair0589 589 pair_query0589.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0294 pair0589 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0294 pair0589 4 36 9 31 0 0 0 0 0 pair_query0294.permutations pair_query0589.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0294 pair0589 294 589 100 2 8 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0294 pair_query0589 holo_map100 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 9
    31 36 72 2 24 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0277 ordered_query2113 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0676 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 31 9 36 44 3 1 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0299 ordered_query0639 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 9 31 4 44 3 13 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2421 ordered_query2081 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 31 9 4 72 2 13 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2443 ordered_query0607 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0385 (by decide +kernel) )) scalar065_10)

theorem coefficient_0294_0647 :
    rowColumnCheck integerGrams directData pair0294 647 = true :=
  row_decoded_column integerGrams directData pair0294 pair0647 647 pair_query0647.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0294 pair0647 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0294 pair0647 4 36 10 32 0 0 0 0 0 pair_query0294.permutations pair_query0647.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0294 pair0647 294 647 100 2 8 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0294 pair_query0647 holo_map100 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    10 32 36 200 2 24 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0278 ordered_query2180 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0676 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 32 10 36 172 3 1 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0300 ordered_query0706 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 10 32 4 172 3 13 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2422 ordered_query2148 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 32 10 4 200 2 13 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2444 ordered_query0674
    mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0385 (by decide +kernel) )) scalar065_10)

theorem coefficient_0294_0704 :
    rowColumnCheck integerGrams directData pair0294 704 = true :=
  row_decoded_column integerGrams directData pair0294 pair0704 704 pair_query0704.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0294 pair0704 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0294 pair0704 4 36 11 33 0 0 0 0 0 pair_query0294.permutations pair_query0704.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0294 pair0704 294 704 100 2 8 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0294 pair_query0704 holo_map100 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    11 33 36 192 2 24 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0279 ordered_query2247 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0676 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 33 11 36 164 3 1 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0301 ordered_query0773 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 11 33 4 164 3 13 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2423 ordered_query2215 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 33 11 4 192 2 13 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2445 ordered_query0741
    mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0385 (by decide +kernel) )) scalar065_10)

theorem coefficient_0294_0760 :
    rowColumnCheck integerGrams directData pair0294 760 = true :=
  row_decoded_column integerGrams directData pair0294 pair0760 760 pair_query0760.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0294 pair0760 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0294 pair0760 4 36 12 34 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0294.permutations
    pair_query0760.permutations (row_hnum_of_cached_queries integerGrams directData pair0294 pair0760 294 760 100 2 8 9 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0294 pair_query0760 holo_map100 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 12 34 36 68 1 20 26 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0280 ordered_query2314 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0826 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 34 12 36 32 1 4 6 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0302 ordered_query0840 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 12 34 4 32 1 16 14 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query2424 ordered_query2282 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0654 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 36 34 12 4 68 1 36 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2446 ordered_query0808 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1470 (by decide +kernel) )) scalar030_02)

theorem coefficient_0294_0964 :
    rowColumnCheck integerGrams directData pair0294 964 = true :=
  row_decoded_column integerGrams directData pair0294 pair0964 964 pair_query0964.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0294 pair0964 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0294 pair0964 4 36 16 28 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0294.permutations
    pair_query0964.permutations (row_hnum_of_cached_queries integerGrams directData pair0294 pair0964 294 964 100 2 8 11 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0294
    pair_query0964 holo_map100 holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 16 28 36 6 2 1 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0284 ordered_query1912 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    28 16 36 98 2 9 20 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0296 ordered_query1108 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 16 28 4 98 2 25 18 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query2428 ordered_query1880 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36
    28 16 4 6 2 27 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query2440 ordered_query1076 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0766 (by decide +kernel) )) scalar047_00)

theorem coefficient_0294_1159 :
    rowColumnCheck integerGrams directData pair0294 1159 = true :=
  row_decoded_column integerGrams directData pair0294 pair1159 1159 pair_query1159.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0294 pair1159 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0294 pair1159 4 36 20 29 0 0 0 0 0 pair_query0294.permutations pair_query1159.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0294 pair1159 294 1159 100 2 8 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0294 pair_query1159 holo_map100 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    20 29 36 2 1 4 26 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0288 ordered_query1979 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0186 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 29 20 36 102 2 8 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0297 ordered_query1376 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 20 29 4 102 2 27 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2432 ordered_query1947 mixed_map102 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 29 20 4 2 1 36 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2441 ordered_query1344
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1454 (by decide +kernel) )) scalar065_10)

theorem coefficient_0294_1199 :
    rowColumnCheck integerGrams directData pair0294 1199 = true :=
  row_decoded_column integerGrams directData pair0294 pair1199 1199 pair_query1199.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0294 pair1199 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0294
    pair1199 4 36 21 23 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0294.permutations pair_query1199.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0294 pair1199 294 1199 100 2 8 10 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0294 pair_query1199
    holo_map100 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 21 23 36 66 2 9 20 28 (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165
    IntegerQuarticData.mixed2 ordered_query0289 ordered_query1577 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    23 21 36 38 2 1 22 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0291 ordered_query1443 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 21 23 4 38 2 27 10 28 (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query2433
    ordered_query1545 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0766 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 23 21 4 66 2 25 18 28 1 (-1)
    (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query2435 ordered_query1411 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718
    (by decide +kernel) )) scalar030_01)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
