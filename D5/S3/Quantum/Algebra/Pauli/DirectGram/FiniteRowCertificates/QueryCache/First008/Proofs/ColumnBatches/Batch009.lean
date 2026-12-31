/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch009
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch009.coefficient_0553_1997
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0553_1997 :
    rowColumnCheck integerGrams directData pair0553 1997 = true :=
  row_decoded_column integerGrams directData pair0553 pair1997 1997 pair_query1997.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0553 pair1997 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0553 pair1997 8 53 43 62 0 0 0 0 0 pair_query0553.permutations pair_query1997.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0553 pair1997 553 1997 21 2 8 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0553 pair_query1997 holo_map021 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    43 62 53 5 2 8 26 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0579 ordered_query4207 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 62 43 53 16 1 5 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0598 ordered_query2934 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 43 62 8 16 1 26 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3594 ordered_query4162
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 62 43 8 5 2 23 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3613 ordered_query2889 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0554_0554 :
    rowColumnCheck integerGrams directData pair0554 554 = true :=
  row_decoded_column integerGrams directData pair0554 pair0554 554 pair_query0554.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0554 pair0554 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0554 pair0554 8 54 8 54 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0554.permutations
    pair_query0554.permutations (row_hnum_of_cached_queries integerGrams directData pair0554 pair0554 554 554 87 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0554
    pair_query0554 holo_map087 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 54 54 0 0 8 54 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query3672 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0590 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 54 8 54 87 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0590 ordered_query0590 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 8 54 8 87 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3626 ordered_query3626 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54
    54 8 8 0 0 54 8 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3672 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3626 (by decide +kernel) )) scalar030_06)

theorem coefficient_0554_0988 :
    rowColumnCheck integerGrams directData pair0554 988 = true :=
  row_decoded_column integerGrams directData pair0554 pair0988 988 pair_query0988.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0554 pair0988 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0554
    pair0988 8 54 16 52 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0554.permutations pair_query0988.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0554 pair0988 554 988 87 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0554 pair_query0988 holo_map087
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 16 52 54 70 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0552 ordered_query3538 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 52 16 54 17 1 5 7 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0588 ordered_query1126 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 16 52 8 17 1 17 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3634
    ordered_query3492 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0695 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 52 16 8 70 2 15 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3670 ordered_query1080 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0554_1183 :
    rowColumnCheck integerGrams directData pair0554 1183 = true :=
  row_decoded_column integerGrams directData pair0554 pair1183 1183 pair_query1183.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0554 pair1183 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0554 pair1183 8 54 20 53 0 0 0 0 0 pair_query0554.permutations pair_query1183.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0554 pair1183 554 1183 87 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0554 pair_query1183 holo_map087 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 20
    53 54 66 2 8 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0556 ordered_query3605 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0230 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 53 20 54 21 2 8 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0589 ordered_query1394 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 20 53 8 21 2 14 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3638 ordered_query3559 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 53 20 8 66 2 15 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3671 ordered_query1348 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) )) scalar065_10)

theorem coefficient_0554_1223 :
    rowColumnCheck integerGrams directData pair0554 1223 = true :=
  row_decoded_column integerGrams directData pair0554 pair1223 1223 pair_query1223.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0554 pair1223 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0554
    pair1223 8 54 21 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0554.permutations pair_query1223.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0554 pair1223 554 1223 87 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0554 pair_query1223 holo_map087
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 21 47 54 2 1 5 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0557 ordered_query3203 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 47
    21 54 85 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0583 ordered_query1461 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 21 47 8 85 2 14 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3639
    ordered_query3157 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 47 21 8 2 1 18 15 40 1 1
    (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3665 ordered_query1415 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0735 (by decide +kernel) )) scalar030_03)

theorem coefficient_0554_1272 :
    rowColumnCheck integerGrams directData pair0554 1272 = true :=
  row_decoded_column integerGrams directData pair0554 pair1272 1272 pair_query1272.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0554 pair1272 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0554 pair1272 8 54 22 51 0 0 0 0 0 pair_query0554.permutations pair_query1272.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0554 pair1272 554 1272 87 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0554 pair_query1272 holo_map087 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 22
    51 54 6 2 8 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0558 ordered_query3471 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0230 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 51 22 54 81 2 8 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0587 ordered_query1528 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0229
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 22 51 8 81 2 14 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3640 ordered_query3425 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 51 22 8 6 2 15 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3669 ordered_query1482 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) )) scalar065_10)

theorem coefficient_0554_1526 :
    rowColumnCheck integerGrams directData pair0554 1526 = true :=
  row_decoded_column integerGrams directData pair0554 pair1526 1526 pair_query1526.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0554 pair1526 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0554 pair1526 8 54 28 56 0 0 0 0 0 pair_query0554.permutations pair_query1526.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0554 pair1526 554 1526 87 3 0 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0554 pair_query1526 holo_map087 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 28 56
    54 34 1 5 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0564 ordered_query3806 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 56 28 54 117 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0592 ordered_query1930 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 28 56 8 117 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3646 ordered_query3760
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 56 28 8 34 1 28 15 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3674 ordered_query1884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1135 (by decide +kernel) )) scalar065_10)

theorem coefficient_0554_1770 :
    rowColumnCheck integerGrams directData pair0554 1770 = true :=
  row_decoded_column integerGrams directData pair0554 pair1770 1770 pair_query1770.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0554 pair1770 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0554 pair1770 8 54 35 55 0 0 0 0 0 pair_query0554.permutations pair_query1770.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0554 pair1770 554 1770 87 3 0 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0554 pair_query1770 holo_map087 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 35 55
    54 32 1 5 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0571 ordered_query3739 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0228 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 55 35 54 119 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0591 ordered_query2399 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 35 55 8 119 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3653 ordered_query3693 mixed_map119 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 55 35 8 32 1 38 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3673 ordered_query2353
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1535 (by decide +kernel) )) scalar065_10)

theorem coefficient_0554_1975 :
    rowColumnCheck integerGrams directData pair0554 1975 = true :=
  row_decoded_column integerGrams directData pair0554 pair1975 1975 pair_query1975.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0554 pair1975 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0554 pair1975 8 54 42 64 0 0 0 0 0 pair_query0554.permutations pair_query1975.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0554 pair1975 554 1975 87 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0554 pair_query1975 holo_map087 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 42
    64 54 1 1 5 37 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0578 ordered_query4342 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0237 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 64 42 54 86 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0600 ordered_query2868 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 42 64 8 86 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3660 ordered_query4296
    First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 64 42 8 1 1 27 15 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3682 ordered_query2822 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1095 (by decide +kernel) )) scalar065_10)

theorem coefficient_0554_2020 :
    rowColumnCheck integerGrams directData pair0554 2020 = true :=
  row_decoded_column integerGrams directData pair0554 pair2020 2020 pair_query2020.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0554 pair2020 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0554 pair2020 8 54 44 62 0 0 0 0 0 pair_query0554.permutations pair_query2020.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0554 pair2020 554 2020 87 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0554 pair_query2020 holo_map087 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 44
    62 54 71 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0580 ordered_query4208 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 62 44 54 16 1 5 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0598 ordered_query3002 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 44 62 8 16 1 27 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3662 ordered_query4162 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 62 44 8 71 3 15 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3680
    ordered_query2956 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0555_0555 :
    rowColumnCheck integerGrams directData pair0555 555 = true :=
  row_decoded_column integerGrams directData pair0555 pair0555 555 pair_query0555.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0555 pair0555 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0555 pair0555 8 55 8 55 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0555.permutations
    pair_query0555.permutations (row_hnum_of_cached_queries integerGrams directData pair0555 pair0555 555 555 119 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0555
    pair_query0555 holo_map119 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 55 55 0 0 8 55 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query3740 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0591 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 55 8 55 119 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0591 ordered_query0591 mixed_map119 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 8 55 8 119 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3693 ordered_query3693 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55
    55 8 8 0 0 55 8 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3740 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3693 (by decide +kernel) )) scalar030_06)

theorem coefficient_0555_1232 :
    rowColumnCheck integerGrams directData pair0555 1232 = true :=
  row_decoded_column integerGrams directData pair0555 pair1232 1232 pair_query1232.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0555 pair1232 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0555 pair1232 8 55 21 56 0 0 0 0 0 pair_query0555.permutations pair_query1232.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0555 pair1232 555 1232 119 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0555 pair_query1232 holo_map119 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    21 56 55 2 1 5 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0557 ordered_query3807 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 56 21 55 117 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0592 ordered_query1462 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 21 56 8 117 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3706 ordered_query3760
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 56 21 8 2 1 28 15 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3741 ordered_query1415 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1135 (by decide +kernel) )) scalar065_10)

theorem coefficient_0555_1317 :
    rowColumnCheck integerGrams directData pair0555 1317 = true :=
  row_decoded_column integerGrams directData pair0555 pair1317 1317 pair_query1317.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0555 pair1317 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0555
    pair1317 8 55 23 52 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0555.permutations pair_query1317.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0555 pair1317 555 1317 119 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0555 pair_query1317 holo_map119
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 23 52 55 102 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0559 ordered_query3539 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 52 23 55 17 1 5 8 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0588 ordered_query1596 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 23 52 8 17 1 18 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3708
    ordered_query3492 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0735 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 52 23 8 102 2 15 10
    28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3737 ordered_query1549 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0555_1484 :
    rowColumnCheck integerGrams directData pair0555 1484 = true :=
  row_decoded_column integerGrams directData pair0555 pair1484 1484 pair_query1484.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0555 pair1484 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0555 pair1484 8 55 27 53 0 0 0 0 0 pair_query0555.permutations pair_query1484.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0555 pair1484 555 1484 119 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0555 pair_query1484 holo_map119 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    27 53 55 98 2 8 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0563 ordered_query3606 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0230 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 53 27 55 21 2 8 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0589 ordered_query1864 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 27 53 8 21 2 15 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3712 ordered_query3559 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 53 27 8 98 2 15 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3738 ordered_query1817 mixed_map098
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) )) scalar065_10)

theorem coefficient_0555_1517 :
    rowColumnCheck integerGrams directData pair0555 1517 = true :=
  row_decoded_column integerGrams directData pair0555 pair1517 1517 pair_query1517.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0555 pair1517 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0555
    pair1517 8 55 28 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0555.permutations pair_query1517.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0555 pair1517 555 1517 119 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0555 pair_query1517 holo_map119
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 28 47 55 34 1 5 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0564 ordered_query3204 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 47
    28 55 85 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0583 ordered_query1931 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 28 47 8 85 2 15 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3713
    ordered_query3157 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 47 28 8 34 1 18 15 40 1 1
    (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3732 ordered_query1884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0735 (by decide +kernel) )) scalar030_03)

theorem coefficient_0555_1559 :
    rowColumnCheck integerGrams directData pair0555 1559 = true :=
  row_decoded_column integerGrams directData pair0555 pair1559 1559 pair_query1559.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0555 pair1559 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0555 pair1559 8 55 29 51 0 0 0 0 0 pair_query0555.permutations pair_query1559.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0555 pair1559 555 1559 119 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0555 pair_query1559 holo_map119 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    29 51 55 38 2 8 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0565 ordered_query3472 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0230 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 51 29 55 81 2 8 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0587 ordered_query1998 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 29 51 8 81 2 15 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3714 ordered_query3425 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 51 29 8 38 2 15 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3736 ordered_query1951 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) )) scalar065_10)

theorem coefficient_0555_1769 :
    rowColumnCheck integerGrams directData pair0555 1769 = true :=
  row_decoded_column integerGrams directData pair0555 pair1769 1769 pair_query1769.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0555 pair1769 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0555 pair1769 8 55 35 54 0 0 0 0 0 pair_query0555.permutations pair_query1769.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0555 pair1769 555 1769 119 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0555 pair_query1769 holo_map119 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    35 54 55 32 1 5 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0571 ordered_query3673 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 54 35 55 87 3 0 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0590 ordered_query2400 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 35 54 8 87 3 12 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3720 ordered_query3626 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 54 35 8 32 1 28 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3739 ordered_query2353
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1135 (by decide +kernel) )) scalar065_10)

theorem coefficient_0555_1976 :
    rowColumnCheck integerGrams directData pair0555 1976 = true :=
  row_decoded_column integerGrams directData pair0555 pair1976 1976 pair_query1976.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0555 pair1976 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0555 pair1976 8 55 42 65 0 0 0 0 0 pair_query0555.permutations pair_query1976.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0555 pair1976 555 1976 119 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0555 pair_query1976 holo_map119 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    42 65 55 1 1 5 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0578 ordered_query4410 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 65 42 55 118 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0601 ordered_query2869 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 42 65 8 118 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3727 ordered_query4363
    First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 65 42 8 1 1 28 15 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3750 ordered_query2822 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1135 (by decide +kernel) )) scalar065_10)

theorem coefficient_0555_2042 :
    rowColumnCheck integerGrams directData pair0555 2042 = true :=
  row_decoded_column integerGrams directData pair0555 pair2042 2042 pair_query2042.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0555 pair2042 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0555 pair2042 8 55 45 62 0 0 0 0 0 pair_query0555.permutations pair_query2042.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0555 pair2042 555 2042 119 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0555 pair_query2042 holo_map119 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    45 62 55 103 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0581 ordered_query4209 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 62 45 55 16 1 5 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0598 ordered_query3070 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0238 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 45 62 8 16 1 28 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3730 ordered_query4162
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 62 45 8 103 3 15 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3747 ordered_query3023 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0556_0556 :
    rowColumnCheck integerGrams directData pair0556 556 = true :=
  row_decoded_column integerGrams directData pair0556 pair0556 556 pair_query0556.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0556 pair0556 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0556 pair0556 8 56 8 56 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0556.permutations
    pair_query0556.permutations (row_hnum_of_cached_queries integerGrams directData pair0556 pair0556 556 556 117 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0556
    pair_query0556 holo_map117 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 56 56 0 0 8 56 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query3808 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0592 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 56 8 56 117 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0592 ordered_query0592 First066Data.first066_mixed_map117
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 8 56 8 117 3 11 11 18 1 1 64675141289472036797976301800
    64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query3760 ordered_query3760 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 56 56 8 8 0 0 56 8 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3808 ordered_query0544
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3760 (by decide +kernel) )) scalar030_06)

theorem coefficient_0556_1231 :
    rowColumnCheck integerGrams directData pair0556 1231 = true :=
  row_decoded_column integerGrams directData pair0556 pair1231 1231 pair_query1231.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0556 pair1231 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0556 pair1231 8 56 21 55 0 0 0 0 0 pair_query0556.permutations pair_query1231.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0556 pair1231 556 1231 117 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0556 pair_query1231 holo_map117 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    21 55 56 2 1 5 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0557 ordered_query3741 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0228 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 55 21 56 119 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0591 ordered_query1463 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 21 55 8 119 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3773 ordered_query3693 mixed_map119 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 55 21 8 2 1 38 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3807 ordered_query1415
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1535 (by decide +kernel) )) scalar065_10)

theorem coefficient_0556_1524 :
    rowColumnCheck integerGrams directData pair0556 1524 = true :=
  row_decoded_column integerGrams directData pair0556 pair1524 1524 pair_query1524.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0556 pair1524 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0556 pair1524 8 56 28 54 0 0 0 0 0 pair_query0556.permutations pair_query1524.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0556 pair1524 556 1524 117 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0556 pair_query1524 holo_map117 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    28 54 56 34 1 5 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0564 ordered_query3674 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0228 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 54 28 56 87 3 0 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0590 ordered_query1932 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 28 54 8 87 3 13 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3780 ordered_query3626 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 54 28 8 34 1 38 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3806 ordered_query1884
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1535 (by decide +kernel) )) scalar065_10)

theorem coefficient_0556_1597 :
    rowColumnCheck integerGrams directData pair0556 1597 = true :=
  row_decoded_column integerGrams directData pair0556 pair1597 1597 pair_query1597.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0556 pair1597 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0556
    pair1597 8 56 30 52 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0556.permutations pair_query1597.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0556 pair1597 556 1597 117 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0556 pair_query1597 holo_map117
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 30 52 56 100 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0566 ordered_query3540 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 52
    30 56 17 1 5 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0588 ordered_query2066 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 30 52 8 17 1 19 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950)
    IntegerQuarticData.mixed1 ordered_query3782 ordered_query3492 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0775 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 56 52 30 8 100 2 15 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3804 ordered_query2018 First066Data.first066_mixed_map100
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430 (by decide +kernel) )) scalar030_04)

theorem coefficient_0556_1736 :
    rowColumnCheck integerGrams directData pair0556 1736 = true :=
  row_decoded_column integerGrams directData pair0556 pair1736 1736 pair_query1736.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0556 pair1736 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0556 pair1736 8 56 34 53 0 0 0 0 0 pair_query0556.permutations pair_query1736.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0556 pair1736 556 1736 117 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0556 pair_query1736 holo_map117 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    34 53 56 96 2 8 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0570 ordered_query3607 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0230 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 53 34 56 21 2 8 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0589 ordered_query2334 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 34 53 8 21 2 16 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3786 ordered_query3559 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 53 34 8 96 2 15 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3805 ordered_query2286
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) )) scalar065_10)

theorem coefficient_0556_1762 :
    rowColumnCheck integerGrams directData pair0556 1762 = true :=
  row_decoded_column integerGrams directData pair0556 pair1762 1762 pair_query1762.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0556 pair1762 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0556
    pair1762 8 56 35 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0556.permutations pair_query1762.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0556 pair1762 556 1762 117 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0556 pair_query1762 holo_map117
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 35 47 56 32 1 5 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0571 ordered_query3205 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 47
    35 56 85 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0583 ordered_query2401 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 35 47 8 85 2 16 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3787
    ordered_query3157 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 47 35 8 32 1 18 15 40 1 1
    (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3799 ordered_query2353 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0735 (by decide +kernel) )) scalar030_03)

theorem coefficient_0556_1797 :
    rowColumnCheck integerGrams directData pair0556 1797 = true :=
  row_decoded_column integerGrams directData pair0556 pair1797 1797 pair_query1797.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0556 pair1797 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0556 pair1797 8 56 36 51 0 0 0 0 0 pair_query0556.permutations pair_query1797.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0556 pair1797 556 1797 117 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0556 pair_query1797 holo_map117 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    36 51 56 36 2 8 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0572 ordered_query3473 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0230 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 51 36 56 81 2 8 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0587 ordered_query2468 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 36 51 8 81 2 16 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3788 ordered_query3425 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 51 36 8 36 2 15 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3803 ordered_query2420
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) )) scalar065_10)

theorem coefficient_0556_1977 :
    rowColumnCheck integerGrams directData pair0556 1977 = true :=
  row_decoded_column integerGrams directData pair0556 pair1977 1977 pair_query1977.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0556 pair1977 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0556 pair1977 8 56 42 66 0 0 0 0 0 pair_query0556.permutations pair_query1977.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0556 pair1977 556 1977 117 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0556 pair_query1977 holo_map117 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    42 66 56 1 1 5 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0578 ordered_query4478 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 66 42 56 116 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0602 ordered_query2870 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 42 66 8 116 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3794 ordered_query4430
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 66 42 8 1 1 29 15 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3818 ordered_query2822 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1175 (by decide +kernel) )) scalar065_10)

theorem coefficient_0556_2063 :
    rowColumnCheck integerGrams directData pair0556 2063 = true :=
  row_decoded_column integerGrams directData pair0556 pair2063 2063 pair_query2063.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0556 pair2063 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0556 pair2063 8 56 46 62 0 0 0 0 0 pair_query0556.permutations pair_query2063.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0556 pair2063 556 2063 117 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0556 pair_query2063 holo_map117 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    46 62 56 101 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0582 ordered_query4210 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 62 46 56 16 1 5 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0598 ordered_query3138 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0239 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 46 62 8 16 1 29 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3798 ordered_query4162
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 62 46 8 101 3 15 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3814 ordered_query3090 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0557_0062 :
    rowColumnCheck integerGrams directData pair0557 62 = true :=
  row_decoded_column integerGrams directData pair0557 pair0062 62 pair_query0062.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0557 pair0062 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0557 pair0062 8 57 0 62 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0557.permutations
    pair_query0062.permutations (row_hnum_of_cached_queries integerGrams directData pair0557 pair0062 557 62 84 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0557
    pair_query0062 holo_map084 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 0 62 57 68 1 10 19 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0536 ordered_query4211 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0419 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    62 0 57 16 1 5 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0598 ordered_query0057 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 0 62 8 16 1 10 15 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query3819 ordered_query4162 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0415 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 57 62 0 8 68 1 9 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query3881 ordered_query0008 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0360 (by decide +kernel) )) scalar030_05)

theorem coefficient_0557_0321 :
    rowColumnCheck integerGrams directData pair0557 321 = true :=
  row_decoded_column integerGrams directData pair0557 pair0321 321 pair_query0321.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0557 pair0321 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0557 pair0321 8 57 4 63 0 0 0 0 0 pair_query0557.permutations pair_query0321.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0557 pair0321 557 321 84 2 1 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0557 pair_query0321 holo_map084 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 4
    63 57 64 1 20 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0540 ordered_query4278 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0819 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 63 4 57 20 2 8 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0599 ordered_query0325 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 4 63 8 20 2 10 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3823 ordered_query4229
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 63 4 8 64 1 9 30 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query3882 ordered_query0276 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0390 (by decide +kernel) )) scalar065_10)

theorem coefficient_0557_0557 :
    rowColumnCheck integerGrams directData pair0557 557 = true :=
  row_decoded_column integerGrams directData pair0557 pair0557 557 pair_query0557.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0557 pair0557 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0557
    pair0557 8 57 8 57 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0557.permutations pair_query0557.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0557 pair0557 557 557 84 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0557 pair_query0557 holo_map084 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 57 57 0 0 8 57 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0544
    ordered_query3876 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0593 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 57 8 57 84 2 1 1 28 1
    1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0593 ordered_query0593 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 8 57 8 84 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query3827
    ordered_query3827 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 57 8 8 0 0 57 8 67 1
    1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query3876 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3827 (by decide +kernel) )) scalar030_07)

theorem coefficient_0557_0616 :
    rowColumnCheck integerGrams directData pair0557 616 = true :=
  row_decoded_column integerGrams directData pair0557 pair0616 616 pair_query0616.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0557 pair0616 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0557 pair0616 8 57 9 58 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0557.permutations
    pair_query0616.permutations (row_hnum_of_cached_queries integerGrams directData pair0557 pair0616 557 616 84 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0557
    pair_query0616 holo_map084 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 9 58 57 8 1 2 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0545 ordered_query3943 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    58 9 57 92 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0594 ordered_query0660 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 9 58 8 92 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3828
    ordered_query3894 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 58 9 8 8 1 9 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3877 ordered_query0611 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0372
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0557_0674 :
    rowColumnCheck integerGrams directData pair0557 674 = true :=
  row_decoded_column integerGrams directData pair0557 pair0674 674 pair_query0674.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0557 pair0674 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0557 pair0674 8 57 10 59 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0557.permutations
    pair_query0674.permutations (row_hnum_of_cached_queries integerGrams directData pair0557 pair0674 557 674 84 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0557
    pair_query0674 holo_map084 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10 59 57 136 1 2 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0546 ordered_query4010 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    59 10 57 220 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0595 ordered_query0727 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 10 59 8 220 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3829
    ordered_query3961 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 59 10 8 136 1 9 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3878 ordered_query0678 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0372
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0557_0731 :
    rowColumnCheck integerGrams directData pair0557 731 = true :=
  row_decoded_column integerGrams directData pair0557 pair0731 731 pair_query0731.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0557 pair0731 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0557 pair0731 8 57 11 60 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0557.permutations
    pair_query0731.permutations (row_hnum_of_cached_queries integerGrams directData pair0557 pair0731 557 731 84 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0557
    pair_query0731 holo_map084 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11 60 57 128 1 2 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0547 ordered_query4077 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    60 11 57 212 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0596 ordered_query0794 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 11 60 8 212 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3830
    ordered_query4028 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 60 11 8 128 1 9 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3879 ordered_query0745 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0372
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0557_0787 :
    rowColumnCheck integerGrams directData pair0557 787 = true :=
  row_decoded_column integerGrams directData pair0557 pair0787 787 pair_query0787.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0557 pair0787 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0557 pair0787 8 57 12 61 0 0 0 0 0 pair_query0557.permutations pair_query0787.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0557 pair0787 557 787 84 2 1 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0557 pair_query0787 holo_map084 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 12
    61 57 4 1 20 19 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0548 ordered_query4144 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0819 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 61 12 57 80 2 8 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0597 ordered_query0861 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 12 61 8 80 2 10 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3831 ordered_query4095 First066Data.first066_mixed_map080
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 61 12 8 4 1 9 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3880
    ordered_query0812 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0390 (by decide +kernel) )) scalar065_10)

theorem coefficient_0557_1240 :
    rowColumnCheck integerGrams directData pair0557 1240 = true :=
  row_decoded_column integerGrams directData pair0557 pair1240 1240 pair_query1240.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0557 pair1240 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0557 pair1240 8 57 21 64 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0557.permutations
    pair_query1240.permutations (row_hnum_of_cached_queries integerGrams directData pair0557 pair1240 557 1240 84 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0557
    pair_query1240 holo_map084 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 21 64 57 2 1 5 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0557 ordered_query4345 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0219 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 64 21 57 86 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0600 ordered_query1464 First066Data.first066_mixed_map086
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 21 64 8 86 3 7 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3840 ordered_query4296 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 64 21 8 2 1 9 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3883 ordered_query1415 First066Data.first066_mixed_map002
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0375 (by decide +kernel) )) scalar063_03)

theorem coefficient_0557_1535 :
    rowColumnCheck integerGrams directData pair0557 1535 = true :=
  row_decoded_column integerGrams directData pair0557 pair1535 1535 pair_query1535.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0557 pair1535 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0557 pair1535 8 57 28 65 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0557.permutations
    pair_query1535.permutations (row_hnum_of_cached_queries integerGrams directData pair0557 pair1535 557 1535 84 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0557
    pair_query1535 holo_map084 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 28 65 57 34 1 5 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0564 ordered_query4412 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0219 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 65 28 57 118 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0601 ordered_query1933 First066Data.first066_mixed_map118
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 28 65 8 118 3 7 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3847 ordered_query4363 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 65 28 8 34 1 9 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3884 ordered_query1884 First066Data.first066_mixed_map034
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0375 (by decide +kernel) )) scalar063_03)

theorem coefficient_0557_1781 :
    rowColumnCheck integerGrams directData pair0557 1781 = true :=
  row_decoded_column integerGrams directData pair0557 pair1781 1781 pair_query1781.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0557 pair1781 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0557 pair1781 8 57 35 66 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0557.permutations
    pair_query1781.permutations (row_hnum_of_cached_queries integerGrams directData pair0557 pair1781 557 1781 84 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0557
    pair_query1781 holo_map084 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 35 66 57 32 1 5 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0571 ordered_query4479 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0219 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 66 35 57 116 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0602 ordered_query2402 First066Data.first066_mixed_map116
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 35 66 8 116 3 7 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3854 ordered_query4430 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 66 35 8 32 1 9 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3885 ordered_query2353 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0375 (by decide +kernel) )) scalar063_03)

theorem coefficient_0557_1828 :
    rowColumnCheck integerGrams directData pair0557 1828 = true :=
  row_decoded_column integerGrams directData pair0557 pair1828 1828 pair_query1828.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0557 pair1828 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0557 pair1828 8 57 37 52 0 0 0 0 0 pair_query0557.permutations pair_query1828.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0557 pair1828 557 1828 84 2 1 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0557 pair_query1828 holo_map084 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    37 52 57 69 2 1 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0573 ordered_query3541 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 52 37 57 17 1 5 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0588 ordered_query2536 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0220 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 37 52 8 17 1 30 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3856 ordered_query3492
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1215 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 52 37 8 69 2 24 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3871 ordered_query2487 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) )) scalar065_10)

theorem coefficient_0557_1939 :
    rowColumnCheck integerGrams directData pair0557 1939 = true :=
  row_decoded_column integerGrams directData pair0557 pair1939 1939 pair_query1939.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0557 pair1939 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0557
    pair1939 8 57 41 53 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0557.permutations pair_query1939.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0557 pair1939 557 1939 84 2 1 13 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0557 pair_query1939 holo_map084
    holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 41 53 57 65 2 8 21 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0577 ordered_query3608 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 53 41 57 21 2 8 21 28 1
    (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0589 ordered_query2804 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0245
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 41 53 8 21 2 24 19 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query3860 ordered_query3559
    mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 53 41 8 65 2 24 19 28 1 (-1) (-36054716399599463140659507423)
    36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query3872 ordered_query2755 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691 (by decide +kernel) )) scalar056_00)

theorem coefficient_0557_1958 :
    rowColumnCheck integerGrams directData pair0557 1958 = true :=
  row_decoded_column integerGrams directData pair0557 pair1958 1958 pair_query1958.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0557 pair1958 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0557 pair1958 8 57 42 47 0 0 0 0 0 pair_query0557.permutations pair_query1958.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0557 pair1958 557 1958 84 2 1 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0557 pair_query1958 holo_map084 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    42 47 57 1 1 5 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0578 ordered_query3206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0220 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 47 42 57 85 2 1 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0583 ordered_query2871 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 42 47 8 85 2 24 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3861 ordered_query3157 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 47 42 8 1 1 30 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3866 ordered_query2822
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0557_1986 :
    rowColumnCheck integerGrams directData pair0557 1986 = true :=
  row_decoded_column integerGrams directData pair0557 pair1986 1986 pair_query1986.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0557 pair1986 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0557 pair1986 8 57 43 51 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0557.permutations
    pair_query1986.permutations (row_hnum_of_cached_queries integerGrams directData pair0557 pair1986 557 1986 84 2 1 12 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0557
    pair_query1986 holo_map084 holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 43 51 57 5 2 8 21 28 1 1 (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0579 ordered_query3474 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    51 43 57 81 2 8 21 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0587 ordered_query2938 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 43 51 8 81 2 24 19 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query3862 ordered_query3425 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57
    51 43 8 5 2 24 19 28 1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query3870 ordered_query2889 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0691 (by decide +kernel) )) scalar056_12)

theorem coefficient_0558_0128 :
    rowColumnCheck integerGrams directData pair0558 128 = true :=
  row_decoded_column integerGrams directData pair0558 pair0128 128 pair_query0128.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0558 pair0128 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0558
    pair0128 8 58 1 62 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0558.permutations pair_query0128.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0558 pair0128 558 128 92 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0558 pair_query0128 holo_map092
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 1 62 58 76 2 10 16 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0537 ordered_query4212 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 62 1 58 16 1 5 1 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0598 ordered_query0125 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 1 62 8 16 1 11 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3887
    ordered_query4162 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0455 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 62 1 8 76 2 7 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3948 ordered_query0075 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0197
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0558_0383 :
    rowColumnCheck integerGrams directData pair0558 383 = true :=
  row_decoded_column integerGrams directData pair0558 pair0383 383 pair_query0383.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0558 pair0383 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0558 pair0383 8 58 5 63 0 0 0 0 0 pair_query0558.permutations pair_query0383.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0558 pair0383 558 383 92 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0558 pair_query0383 holo_map092 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 5
    63 58 72 2 20 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0541 ordered_query4279 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0576 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 63 5 58 20 2 8 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0599 ordered_query0393 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 5 63 8 20 2 11 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3891 ordered_query4229
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 63 5 8 72 2 7 25 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3949 ordered_query0343 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0221 (by decide +kernel) )) scalar065_10)

theorem coefficient_0558_0558 :
    rowColumnCheck integerGrams directData pair0558 558 = true :=
  row_decoded_column integerGrams directData pair0558 pair0558 558 pair_query0558.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0558 pair0558 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0558 pair0558 8 58 8 58 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0558.permutations
    pair_query0558.permutations (row_hnum_of_cached_queries integerGrams directData pair0558 pair0558 558 558 92 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0558
    pair_query0558 holo_map092 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 58 58 0 0 8 58 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query3944 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0594 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 58 8 58 92 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0594 ordered_query0594 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 8 58 8 92 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3894 ordered_query3894 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58
    58 8 8 0 0 58 8 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3944 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3894 (by decide +kernel) )) scalar030_06)

theorem coefficient_0558_0615 :
    rowColumnCheck integerGrams directData pair0558 615 = true :=
  row_decoded_column integerGrams directData pair0558 pair0615 615 pair_query0615.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0558 pair0615 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0558
    pair0615 8 58 9 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0558.permutations pair_query0615.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0558 pair0615 558 615 92 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0558 pair_query0615 holo_map092
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 9 57 58 8 1 2 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0545
    ordered_query3877 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 57 9 58 84 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0593 ordered_query0661 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 9 57 8 84 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3895
    ordered_query3827 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 57 9 8 8 1 19 12 40 1
    1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3943 ordered_query0611 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0772
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0558_0675 :
    rowColumnCheck integerGrams directData pair0558 675 = true :=
  row_decoded_column integerGrams directData pair0558 pair0675 675 pair_query0675.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0558 pair0675 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0558 pair0675 8 58 10 60 0 0 0 0 0 pair_query0558.permutations pair_query0675.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0558 pair0675 558 675 92 3 1 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0558 pair_query0675 holo_map092 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10 60
    58 136 1 2 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0546 ordered_query4078 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0119 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 60 10 58 212 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0596 ordered_query0728 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 10 60 8 212 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3896 ordered_query4028 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 60 10 8 136 1 29 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3946 ordered_query0678
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1172 (by decide +kernel) )) scalar065_10)

theorem coefficient_0558_0730 :
    rowColumnCheck integerGrams directData pair0558 730 = true :=
  row_decoded_column integerGrams directData pair0558 pair0730 730 pair_query0730.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0558 pair0730 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0558 pair0730 8 58 11 59 0 0 0 0 0 pair_query0558.permutations pair_query0730.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0558 pair0730 558 730 92 3 1 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0558 pair_query0730 holo_map092 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11 59
    58 128 1 2 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0547 ordered_query4011 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0109 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 59 11 58 220 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0595 ordered_query0795 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 11 59 8 220 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3897 ordered_query3961 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 59 11 8 128 1 39 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3945 ordered_query0745
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1572 (by decide +kernel) )) scalar065_10)

theorem coefficient_0558_0841 :
    rowColumnCheck integerGrams directData pair0558 841 = true :=
  row_decoded_column integerGrams directData pair0558 pair0841 841 pair_query0841.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0558 pair0841 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0558 pair0841 8 58 13 61 0 0 0 0 0 pair_query0558.permutations pair_query0841.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0558 pair0841 558 841 92 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0558 pair_query0841 holo_map092 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 13
    61 58 12 2 20 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0549 ordered_query4145 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0576 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 61 13 58 80 2 8 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0597 ordered_query0929 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 13 61 8 80 2 11 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3899 ordered_query4095
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 61 13 8 12 2 7 25 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3947 ordered_query0879 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0221 (by decide +kernel) )) scalar065_10)

theorem coefficient_0558_1857 :
    rowColumnCheck integerGrams directData pair0558 1857 = true :=
  row_decoded_column integerGrams directData pair0558 pair1857 1857 pair_query1857.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0558 pair1857 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0558 pair1857 8 58 38 52 0 0 0 0 0 pair_query0558.permutations pair_query1857.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0558 pair1857 558 1857 92 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0558 pair_query1857 holo_map092 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 38
    52 58 77 3 1 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0574 ordered_query3542 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 52 38 58 17 1 5 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0588 ordered_query2604 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0221 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 38 52 8 17 1 31 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3924 ordered_query3492 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 52 38 8 77 3 16 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3938
    ordered_query2554 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) )) scalar065_10)

theorem coefficient_0558_1959 :
    rowColumnCheck integerGrams directData pair0558 1959 = true :=
  row_decoded_column integerGrams directData pair0558 pair1959 1959 pair_query1959.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0558 pair1959 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0558 pair1959 8 58 42 48 0 0 0 0 0 pair_query0558.permutations pair_query1959.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0558 pair1959 558 1959 92 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0558 pair_query1959 holo_map092 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 42
    48 58 1 1 5 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0578 ordered_query3274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0221 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 48 42 58 93 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0584 ordered_query2872 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 42 48 8 93 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3928 ordered_query3224 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 48 42 8 1 1 31 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3934 ordered_query2822
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1255 (by decide +kernel) )) scalar065_10)

theorem coefficient_0559_0193 :
    rowColumnCheck integerGrams directData pair0559 193 = true :=
  row_decoded_column integerGrams directData pair0559 pair0193 193 pair_query0193.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0559 pair0193 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0559
    pair0193 8 59 2 62 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0559.permutations pair_query0193.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0559 pair0193 559 193 220 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0559 pair_query0193 holo_map220
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 2 62 59 204 2 10 16 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0538 ordered_query4213 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 62 2 59 16 1 5 2 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0598 ordered_query0193 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 2 62 8 16 1 12 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3955
    ordered_query4162 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 62 2 8 204 2 7 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4015 ordered_query0142 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0197
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0559_0444 :
    rowColumnCheck integerGrams directData pair0559 444 = true :=
  row_decoded_column integerGrams directData pair0559 pair0444 444 pair_query0444.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0559 pair0444 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0559 pair0444 8 59 6 63 0 0 0 0 0 pair_query0559.permutations pair_query0444.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0559 pair0444 559 444 220 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0559 pair_query0444 holo_map220 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 6
    63 59 200 2 20 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0542 ordered_query4280 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0576 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 63 6 59 20 2 8 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0599 ordered_query0461 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 6 63 8 20 2 12 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3959 ordered_query4229
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 63 6 8 200 2 7 25 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4016 ordered_query0410 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0221 (by decide +kernel) )) scalar065_10)

theorem coefficient_0559_0559 :
    rowColumnCheck integerGrams directData pair0559 559 = true :=
  row_decoded_column integerGrams directData pair0559 pair0559 559 pair_query0559.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0559 pair0559 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0559 pair0559 8 59 8 59 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0559.permutations
    pair_query0559.permutations (row_hnum_of_cached_queries integerGrams directData pair0559 pair0559 559 559 220 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0559
    pair_query0559 holo_map220 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 59 59 0 0 8 59 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query4012 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0595 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 59 8 59 220 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0595 ordered_query0595 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 8 59 8 220 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3961 ordered_query3961 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59
    59 8 8 0 0 59 8 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4012 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3961 (by decide +kernel) )) scalar030_06)

theorem coefficient_0559_0618 :
    rowColumnCheck integerGrams directData pair0559 618 = true :=
  row_decoded_column integerGrams directData pair0559 pair0618 618 pair_query0618.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0559 pair0618 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0559 pair0618 8 59 9 60 0 0 0 0 0 pair_query0559.permutations pair_query0618.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0559 pair0618 559 618 220 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0559 pair_query0618 holo_map220 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 9
    60 59 8 1 2 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0545 ordered_query4079 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0119 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 60 9 59 212 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0596 ordered_query0662 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0022
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 9 60 8 212 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3962 ordered_query4028 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 60 9 8 8 1 29 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4013 ordered_query0611 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1172 (by decide +kernel) )) scalar065_10)

theorem coefficient_0559_0672 :
    rowColumnCheck integerGrams directData pair0559 672 = true :=
  row_decoded_column integerGrams directData pair0559 pair0672 672 pair_query0672.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0559 pair0672 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0559
    pair0672 8 59 10 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0559.permutations pair_query0672.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0559 pair0672 559 672 220 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0559 pair_query0672 holo_map220
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10 57 59 136 1 2 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0546 ordered_query3878 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 57 10 59 84 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0593 ordered_query0729 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 10 57 8 84 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3963
    ordered_query3827 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 57 10 8 136 1 19 12
    40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4010 ordered_query0678 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0772
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0559_0729 :
    rowColumnCheck integerGrams directData pair0559 729 = true :=
  row_decoded_column integerGrams directData pair0559 pair0729 729 pair_query0729.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0559 pair0729 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0559 pair0729 8 59 11 58 0 0 0 0 0 pair_query0559.permutations pair_query0729.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0559 pair0729 559 729 220 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0559 pair_query0729 holo_map220 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11
    58 59 128 1 2 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0547 ordered_query3945 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0119 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 58 11 59 92 3 1 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0594 ordered_query0796 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 11 58 8 92 3 9 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3964 ordered_query3894 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 58 11 8 128 1 29 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4011 ordered_query0745
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1172 (by decide +kernel) )) scalar065_10)

theorem coefficient_0559_0894 :
    rowColumnCheck integerGrams directData pair0559 894 = true :=
  row_decoded_column integerGrams directData pair0559 pair0894 894 pair_query0894.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0559 pair0894 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0559 pair0894 8 59 14 61 0 0 0 0 0 pair_query0559.permutations pair_query0894.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0559 pair0894 559 894 220 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0559 pair_query0894 holo_map220 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 14
    61 59 140 2 20 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0550 ordered_query4146 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0576 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 61 14 59 80 2 8 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0597 ordered_query0997 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 14 61 8 80 2 12 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3967 ordered_query4095
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 61 14 8 140 2 7 25 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4014 ordered_query0946 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0221 (by decide +kernel) )) scalar065_10)

theorem coefficient_0559_1885 :
    rowColumnCheck integerGrams directData pair0559 1885 = true :=
  row_decoded_column integerGrams directData pair0559 pair1885 1885 pair_query1885.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0559 pair1885 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0559 pair1885 8 59 39 52 0 0 0 0 0 pair_query0559.permutations pair_query1885.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0559 pair1885 559 1885 220 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0559 pair_query1885 holo_map220 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    39 52 59 205 3 1 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0575 ordered_query3543 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0033 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 52 39 59 17 1 5 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0588 ordered_query2672 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0222 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 39 52 8 17 1 32 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3992 ordered_query3492
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 52 39 8 205 3 16 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4005 ordered_query2621 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) )) scalar065_10)

theorem coefficient_0559_1960 :
    rowColumnCheck integerGrams directData pair0559 1960 = true :=
  row_decoded_column integerGrams directData pair0559 pair1960 1960 pair_query1960.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0559 pair1960 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0559 pair1960 8 59 42 49 0 0 0 0 0 pair_query0559.permutations pair_query1960.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0559 pair1960 559 1960 220 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0559 pair_query1960 holo_map220 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    42 49 59 1 1 5 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0578 ordered_query3342 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0222 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 49 42 59 221 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0585 ordered_query2873 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 42 49 8 221 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3995 ordered_query3291 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 49 42 8 1 1 32 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4002 ordered_query2822
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1295 (by decide +kernel) )) scalar065_10)

theorem coefficient_0560_0257 :
    rowColumnCheck integerGrams directData pair0560 257 = true :=
  row_decoded_column integerGrams directData pair0560 pair0257 257 pair_query0257.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0560 pair0257 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0560
    pair0257 8 60 3 62 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0560.permutations pair_query0257.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0560 pair0257 560 257 212 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0560 pair_query0257 holo_map212
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 3 62 60 196 2 10 16 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0539 ordered_query4214 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 62 3 60 16 1 5 3 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0598 ordered_query0261 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0203 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 3 62 8 16 1 13 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4023
    ordered_query4162 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0535 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 62 3 8 196 2 7 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4082 ordered_query0209 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0197
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0560_0504 :
    rowColumnCheck integerGrams directData pair0560 504 = true :=
  row_decoded_column integerGrams directData pair0560 pair0504 504 pair_query0504.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0560 pair0504 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0560 pair0504 8 60 7 63 0 0 0 0 0 pair_query0560.permutations pair_query0504.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0560 pair0504 560 504 212 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0560 pair_query0504 holo_map212 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 7
    63 60 192 2 20 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0543 ordered_query4281 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0576 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 63 7 60 20 2 8 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0599 ordered_query0529 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 7 63 8 20 2 13 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4027 ordered_query4229
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 63 7 8 192 2 7 25 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4083 ordered_query0477 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0221 (by decide +kernel) )) scalar065_10)

theorem coefficient_0560_0560 :
    rowColumnCheck integerGrams directData pair0560 560 = true :=
  row_decoded_column integerGrams directData pair0560 pair0560 560 pair_query0560.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0560 pair0560 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0560 pair0560 8 60 8 60 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0560.permutations
    pair_query0560.permutations (row_hnum_of_cached_queries integerGrams directData pair0560 pair0560 560 560 212 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0560
    pair_query0560 holo_map212 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 60 60 0 0 8 60 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query4080 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0596 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 60 8 60 212 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0596 ordered_query0596 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 8 60 8 212 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query4028 ordered_query4028 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60
    60 8 8 0 0 60 8 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4080 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_4028 (by decide +kernel) )) scalar030_06)

theorem coefficient_0560_0617 :
    rowColumnCheck integerGrams directData pair0560 617 = true :=
  row_decoded_column integerGrams directData pair0560 pair0617 617 pair_query0617.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0560 pair0617 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0560 pair0617 8 60 9 59 0 0 0 0 0 pair_query0560.permutations pair_query0617.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0560 pair0617 560 617 212 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0560 pair_query0617 holo_map212 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 9
    59 60 8 1 2 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0545 ordered_query4013 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0109 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 59 9 60 220 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0595 ordered_query0663 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0021
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 9 59 8 220 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4029 ordered_query3961 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 59 9 8 8 1 39 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4079 ordered_query0611 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1572 (by decide +kernel) )) scalar065_10)

theorem coefficient_0560_0673 :
    rowColumnCheck integerGrams directData pair0560 673 = true :=
  row_decoded_column integerGrams directData pair0560 pair0673 673 pair_query0673.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0560 pair0673 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0560 pair0673 8 60 10 58 0 0 0 0 0 pair_query0560.permutations pair_query0673.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0560 pair0673 560 673 212 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0560 pair_query0673 holo_map212 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10
    58 60 136 1 2 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0546 ordered_query3946 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0109 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 58 10 60 92 3 1 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0594 ordered_query0730 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 10 58 8 92 3 10 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4030 ordered_query3894 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 58 10 8 136 1 39 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4078 ordered_query0678
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1572 (by decide +kernel) )) scalar065_10)

theorem coefficient_0560_0728 :
    rowColumnCheck integerGrams directData pair0560 728 = true :=
  row_decoded_column integerGrams directData pair0560 pair0728 728 pair_query0728.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0560 pair0728 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0560
    pair0728 8 60 11 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0560.permutations pair_query0728.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0560 pair0728 560 728 212 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0560 pair_query0728 holo_map212
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11 57 60 128 1 2 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0547 ordered_query3879 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 57 11 60 84 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0593 ordered_query0797 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 11 57 8 84 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4031
    ordered_query3827 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 57 11 8 128 1 19 12
    40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4077 ordered_query0745 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0772
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0560_0946 :
    rowColumnCheck integerGrams directData pair0560 946 = true :=
  row_decoded_column integerGrams directData pair0560 pair0946 946 pair_query0946.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0560 pair0946 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0560 pair0946 8 60 15 61 0 0 0 0 0 pair_query0560.permutations pair_query0946.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0560 pair0946 560 946 212 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0560 pair_query0946 holo_map212 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 15
    61 60 132 2 20 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0551 ordered_query4147 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0576 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 61 15 60 80 2 8 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0597 ordered_query1065 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 15 61 8 80 2 13 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4035 ordered_query4095
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 61 15 8 132 2 7 25 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4081 ordered_query1013 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0221 (by decide +kernel) )) scalar065_10)

theorem coefficient_0560_1912 :
    rowColumnCheck integerGrams directData pair0560 1912 = true :=
  row_decoded_column integerGrams directData pair0560 pair1912 1912 pair_query1912.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0560 pair1912 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0560 pair1912 8 60 40 52 0 0 0 0 0 pair_query0560.permutations pair_query1912.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0560 pair1912 560 1912 212 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0560 pair_query1912 holo_map212 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    40 52 60 197 3 1 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0576 ordered_query3544 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0033 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 52 40 60 17 1 5 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0588 ordered_query2740 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 40 52 8 17 1 33 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4060 ordered_query3492
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1335 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 52 40 8 197 3 16 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4072 ordered_query2688 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) )) scalar065_10)

theorem coefficient_0560_1961 :
    rowColumnCheck integerGrams directData pair0560 1961 = true :=
  row_decoded_column integerGrams directData pair0560 pair1961 1961 pair_query1961.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0560 pair1961 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0560 pair1961 8 60 42 50 0 0 0 0 0 pair_query0560.permutations pair_query1961.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0560 pair1961 560 1961 212 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0560 pair_query1961 holo_map212 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    42 50 60 1 1 5 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0578 ordered_query3410 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0223 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 50 42 60 213 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0586 ordered_query2874 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 42 50 8 213 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4062 ordered_query3358 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 50 42 8 1 1 33 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4070 ordered_query2822
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1335 (by decide +kernel) )) scalar065_10)

theorem coefficient_0561_0063 :
    rowColumnCheck integerGrams directData pair0561 63 = true :=
  row_decoded_column integerGrams directData pair0561 pair0063 63 pair_query0063.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0561 pair0063 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0561 pair0063 8 61 0 63 0 0 0 0 0 pair_query0561.permutations pair_query0063.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0561 pair0063 561 63 80 2 8 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0561 pair_query0063 holo_map080 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 0
    63 61 68 1 10 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0536 ordered_query4282 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0439 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 63 0 61 20 2 8 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0599 ordered_query0061 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 0 63 8 20 2 17 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4087 ordered_query4229
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 63 0 8 68 1 29 0 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4150 ordered_query0008 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1160 (by decide +kernel) )) scalar065_10)

theorem coefficient_0561_0320 :
    rowColumnCheck integerGrams directData pair0561 320 = true :=
  row_decoded_column integerGrams directData pair0561 pair0320 320 pair_query0320.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0561 pair0320 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0561 pair0320 8 61 4 62 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0561.permutations
    pair_query0320.permutations (row_hnum_of_cached_queries integerGrams directData pair0561 pair0320 561 320 80 2 8 9 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0561 pair_query0320 holo_map080 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 4 62 61 64 1 20 29 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0540 ordered_query4215 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0829 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 62 4 61 16 1 5 4 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0598 ordered_query0329 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0204 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 4 62 8 16 1 14 15 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query4091 ordered_query4162 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0575 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 61 62 4 8 64 1 39 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query4149 ordered_query0276 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1590 (by decide +kernel) )) scalar030_02)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
