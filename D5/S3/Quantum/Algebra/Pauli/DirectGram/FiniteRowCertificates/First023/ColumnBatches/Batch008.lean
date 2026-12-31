/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First023/ColumnBatches/Batch008
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First023/ColumnBatches/Batch008.coefficient_1329_1329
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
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

theorem coefficient_1329_1329 :
    rowColumnCheck integerGrams directData pair1329 1329 = true :=
  row_decoded_column integerGrams directData pair1329 pair1329 1329 pair_query1329.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair1329 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1329 pair1329 23 64 23 64 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query1329.permutations
    pair_query1329.permutations (row_hnum_of_cached_queries integerGrams directData pair1329 pair1329 1329 1329 48 2 8 8 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query1329
    pair_query1329 holo_map048 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 23 64 64 0 0 23 64 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query1564 ordered_query4352 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1605 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 23 64 23 64 48 2 8 8 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query1605 ordered_query1605 First066Data.first066_mixed_map048
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 23 64 23 48 2 19 19 28 (-1) (-1) 63741653052967504025033587965
    63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query4311 ordered_query4311 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 64 23 23 0 0 64 23 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query4352 ordered_query1564
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4311 (by decide +kernel) )) scalar047_03)

theorem coefficient_1329_1602 :
    rowColumnCheck integerGrams directData pair1329 1602 = true :=
  row_decoded_column integerGrams directData pair1329 pair1602 1602 pair_query1602.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair1602 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1329 pair1602 23 64 30 57 0 0 0 0 0 pair_query1329.permutations pair_query1602.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1329 pair1602 1329 1602 48 2 8 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1329 pair_query1602 holo_map048 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23
    30 57 64 2 1 20 9 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1571 ordered_query3883 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0809 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 57 30 64 50 2 1 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1598 ordered_query2074 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 30 57 23 50 2 18 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4318 ordered_query3842
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 57 30 23 2 1 19 30 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4345 ordered_query2033 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0790 (by decide +kernel) )) scalar065_10)

theorem coefficient_1329_1639 :
    rowColumnCheck integerGrams directData pair1329 1639 = true :=
  row_decoded_column integerGrams directData pair1329 pair1639 1639 pair_query1639.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair1639 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1329 pair1639 23 64 31 58 0 0 0 0 0 pair_query1329.permutations pair_query1639.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1329 pair1639 1329 1639 48 2 8 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1329 pair_query1639 holo_map048 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23
    31 58 64 10 2 20 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1572 ordered_query3950 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0567 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 58 31 64 58 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1599 ordered_query2141 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 31 58 23 58 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4319 ordered_query3909
    First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 58 31 23 10 2 16 25 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4346 ordered_query2100 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0473 (by decide +kernel) )) scalar065_10)

theorem coefficient_1329_1675 :
    rowColumnCheck integerGrams directData pair1329 1675 = true :=
  row_decoded_column integerGrams directData pair1329 pair1675 1675 pair_query1675.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair1675 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1329 pair1675 23 64 32 59 0 0 0 0 0 pair_query1329.permutations pair_query1675.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1329 pair1675 1329 1675 48 2 8 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1329 pair_query1675 holo_map048 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23
    32 59 64 138 2 20 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1573 ordered_query4017 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0567 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 59 32 64 186 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1600 ordered_query2208 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 32 59 23 186 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4320 ordered_query3976
    First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 59 32 23 138 2 16 25 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4347 ordered_query2167 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0473 (by decide +kernel) )) scalar065_10)

theorem coefficient_1329_1710 :
    rowColumnCheck integerGrams directData pair1329 1710 = true :=
  row_decoded_column integerGrams directData pair1329 pair1710 1710 pair_query1710.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair1710 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1329 pair1710 23 64 33 60 0 0 0 0 0 pair_query1329.permutations pair_query1710.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1329 pair1710 1329 1710 48 2 8 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1329 pair_query1710 holo_map048 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23
    33 60 64 130 2 20 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1574 ordered_query4084 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0567 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 60 33 64 178 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1601 ordered_query2275 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 33 60 23 178 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4321 ordered_query4043
    First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 60 33 23 130 2 16 25 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4348 ordered_query2234 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0473 (by decide +kernel) )) scalar065_10)

theorem coefficient_1329_1744 :
    rowColumnCheck integerGrams directData pair1329 1744 = true :=
  row_decoded_column integerGrams directData pair1329 pair1744 1744 pair_query1744.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair1744 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1329 pair1744 23 64 34 61 0 0 0 0 0 pair_query1329.permutations pair_query1744.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1329 pair1744 1329 1744 48 2 8 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1329 pair_query1744 holo_map048 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23
    34 61 64 6 2 20 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1575 ordered_query4151 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0567 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 61 34 64 54 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1602 ordered_query2342 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 34 61 23 54 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4322 ordered_query4110
    First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 61 34 23 6 2 16 25 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4349 ordered_query2301 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0473 (by decide +kernel) )) scalar065_10)

theorem coefficient_1329_1777 :
    rowColumnCheck integerGrams directData pair1329 1777 = true :=
  row_decoded_column integerGrams directData pair1329 pair1777 1777 pair_query1777.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair1777 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1329 pair1777 23 64 35 62 0 0 0 0 0 pair_query1329.permutations pair_query1777.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1329 pair1777 1329 1777 48 2 8 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1329 pair_query1777 holo_map048 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23
    35 62 64 70 2 20 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1576 ordered_query4218 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0567 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 62 35 64 118 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1603 ordered_query2409 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 35 62 23 118 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4323 ordered_query4177
    First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 62 35 23 70 2 16 25 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4350 ordered_query2368 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0473 (by decide +kernel) )) scalar065_10)

theorem coefficient_1329_1809 :
    rowColumnCheck integerGrams directData pair1329 1809 = true :=
  row_decoded_column integerGrams directData pair1329 pair1809 1809 pair_query1809.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair1809 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1329 pair1809 23 64 36 63 0 0 0 0 0 pair_query1329.permutations pair_query1809.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1329 pair1809 1329 1809 48 2 8 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1329 pair_query1809 holo_map048 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23
    36 63 64 66 2 20 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1577 ordered_query4285 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0567 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 63 36 64 114 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1604 ordered_query2476 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 36 63 23 114 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4324 ordered_query4244
    First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 63 36 23 66 2 16 25 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4351 ordered_query2435 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0473 (by decide +kernel) )) scalar065_10)

theorem coefficient_1329_1832 :
    rowColumnCheck integerGrams directData pair1329 1832 = true :=
  row_decoded_column integerGrams directData pair1329 pair1832 1832 pair_query1832.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair1832 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1329 pair1832 23 64 37 56 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query1329.permutations
    pair_query1832.permutations (row_hnum_of_cached_queries integerGrams directData pair1329 pair1832 1329 1832 48 2 8 11 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query1329
    pair_query1832 holo_map048 holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 37 56 64 35 2 1 23 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query1578 ordered_query3816 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0051 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 23 56 37 64 19 2 8 20 28 1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query1597 ordered_query2543 First066Data.first066_mixed_map019
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 37 56 23 19 2 25 19 28 (-1) 1 34242231940427512342629963675
    (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query4325 ordered_query3775 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 56 37 23 35 2 26 10 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query4344 ordered_query2502
    First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738 (by decide +kernel) )) scalar047_00)

theorem coefficient_1329_2013 :
    rowColumnCheck integerGrams directData pair1329 2013 = true :=
  row_decoded_column integerGrams directData pair1329 pair2013 2013 pair_query2013.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair2013 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1329 pair2013 23 64 44 55 0 0 0 0 0 pair_query1329.permutations pair_query2013.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1329 pair2013 1329 2013 48 2 8 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1329 pair_query2013 holo_map048 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    23 44 55 64 33 2 8 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1585 ordered_query3749 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0246
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 55 44 64 17 1 8 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1596 ordered_query3012 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0347 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 44 55 23 17 1 37 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1
    ordered_query4332 ordered_query3708 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 55
    44 23 33 2 27 19 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4343 ordered_query2971 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel)
    )) scalar065_10)

theorem coefficient_1329_2034 :
    rowColumnCheck integerGrams directData pair1329 2034 = true :=
  row_decoded_column integerGrams directData pair1329 pair2034 2034 pair_query2034.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair2034 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1329 pair2034 23 64 45 54 0 0 0 0 0 pair_query1329.permutations pair_query2034.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1329 pair2034 1329 2034 48 2 8 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1329 pair_query2034 holo_map048 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    23 45 54 64 1 1 8 27 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1586 ordered_query3682 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0347 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 54 45 64 49 2 8 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1595 ordered_query3079 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 45 54 23 49 2 27 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4333 ordered_query3641
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 54 45 23 1 1 37 18 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4342 ordered_query3038 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1498 (by decide +kernel) )) scalar065_10)

theorem coefficient_1329_2048 :
    rowColumnCheck integerGrams directData pair1329 2048 = true :=
  row_decoded_column integerGrams directData pair1329 pair2048 2048 pair_query2048.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair2048 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1329
    pair2048 23 64 46 47 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query1329.permutations pair_query2048.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1329 pair2048 1329 2048 48 2 8 10 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query1329 pair_query2048
    holo_map048 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 46 47 64 3 2 8 20 28 1 1 34243527198477718498674462165 34243527198477718498674462165
    IntegerQuarticData.mixed2 ordered_query1587 ordered_query3213 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 23 47 46 64 51 2 1 23 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query1588 ordered_query3146 First066Data.first066_mixed_map051
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 46 47 23 51 2 26 10 28 1 1 8754044484232528676503037730
    8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query4334 ordered_query3172 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 47 46 23 3 2 25 19 28 1 1 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query4335 ordered_query3105
    First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) )) scalar030_01)

theorem coefficient_1330_0057 :
    rowColumnCheck integerGrams directData pair1330 57 = true :=
  row_decoded_column integerGrams directData pair1330 pair0057 57 pair_query0057.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair0057 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1330 pair0057 23 65 0 57 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query1330.permutations
    pair_query0057.permutations (row_hnum_of_cached_queries integerGrams directData pair1330 pair0057 1330 57 16 1 8 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query1330
    pair_query0057 holo_map016 holo_dim1 holo_nums1 entry_holo1_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 0 57 65 34 1 10 9 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query1541 ordered_query3884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0409 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 23 57 0 65 50 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query1598 ordered_query0065 First066Data.first066_mixed_map050
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 0 57 23 50 2 17 10 28 1 1 (-9808475202645393100055769540)
    (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query4355 ordered_query3842 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 65 57 0 23 34 1 19 0 40 1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query4412 ordered_query0023
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0760 (by decide +kernel) )) scalar057_05)

theorem coefficient_1330_0124 :
    rowColumnCheck integerGrams directData pair1330 124 = true :=
  row_decoded_column integerGrams directData pair1330 pair0124 124 pair_query0124.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair0124 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1330
    pair0124 23 65 1 58 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1330.permutations pair_query0124.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1330 pair0124 1330 124 16 1 8 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1330 pair_query0124 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 1 58 65 42 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query1542 ordered_query3951 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 58 1 65 58 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query1599 ordered_query0132 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 1 58 23 58 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query4356
    ordered_query3909 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 58 1 23 42 2 16 1 28
    1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4413 ordered_query0090 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0449
    (by decide +kernel) )) scalar057_04)

theorem coefficient_1330_0190 :
    rowColumnCheck integerGrams directData pair1330 190 = true :=
  row_decoded_column integerGrams directData pair1330 pair0190 190 pair_query0190.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair0190 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1330
    pair0190 23 65 2 59 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1330.permutations pair_query0190.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1330 pair0190 1330 190 16 1 8 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1330 pair_query0190 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 2 59 65 170 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query1543 ordered_query4018 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 59 2 65 186 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query1600 ordered_query0199 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 2 59 23 186 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query4357
    ordered_query3976 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 59 2 23 170 2 16 1 28
    1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4414 ordered_query0157 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0449
    (by decide +kernel) )) scalar057_04)

theorem coefficient_1330_0255 :
    rowColumnCheck integerGrams directData pair1330 255 = true :=
  row_decoded_column integerGrams directData pair1330 pair0255 255 pair_query0255.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair0255 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1330
    pair0255 23 65 3 60 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1330.permutations pair_query0255.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1330 pair0255 1330 255 16 1 8 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1330 pair_query0255 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 3 60 65 162 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query1544 ordered_query4085 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 60 3 65 178 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query1601 ordered_query0266 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 3 60 23 178 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query4358
    ordered_query4043 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 60 3 23 162 2 16 1 28
    1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4415 ordered_query0224 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0449
    (by decide +kernel) )) scalar057_04)

theorem coefficient_1330_0319 :
    rowColumnCheck integerGrams directData pair1330 319 = true :=
  row_decoded_column integerGrams directData pair1330 pair0319 319 pair_query0319.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair0319 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1330
    pair0319 23 65 4 61 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1330.permutations pair_query0319.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1330 pair0319 1330 319 16 1 8 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1330 pair_query0319 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 4 61 65 38 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query1545 ordered_query4152 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 61 4 65 54 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query1602 ordered_query0333 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 4 61 23 54 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query4359
    ordered_query4110 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 61 4 23 38 2 16 1 28
    1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4416 ordered_query0291 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0449
    (by decide +kernel) )) scalar057_04)

theorem coefficient_1330_0562 :
    rowColumnCheck integerGrams directData pair1330 562 = true :=
  row_decoded_column integerGrams directData pair1330 pair0562 562 pair_query0562.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair0562 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1330
    pair0562 23 65 8 62 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1330.permutations pair_query0562.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1330 pair0562 1330 562 16 1 8 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1330 pair_query0562 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 8 62 65 102 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query1549 ordered_query4219 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 62 8 65 118 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query1603 ordered_query0601 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 8 62 23 118 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query4363
    ordered_query4177 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 62 8 23 102 2 16 1 28
    1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4417 ordered_query0559 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0449
    (by decide +kernel) )) scalar057_04)

theorem coefficient_1330_0789 :
    rowColumnCheck integerGrams directData pair1330 789 = true :=
  row_decoded_column integerGrams directData pair1330 pair0789 789 pair_query0789.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair0789 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1330
    pair0789 23 65 12 63 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1330.permutations pair_query0789.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1330 pair0789 1330 789 16 1 8 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1330 pair_query0789 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 12 63 65 98 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query1553 ordered_query4286 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 63 12 65 114 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query1604 ordered_query0869 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 12 63 23 114 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query4367
    ordered_query4244 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 63 12 23 98 2 16 1 28
    1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4418 ordered_query0827 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0449
    (by decide +kernel) )) scalar057_04)

theorem coefficient_1330_1000 :
    rowColumnCheck integerGrams directData pair1330 1000 = true :=
  row_decoded_column integerGrams directData pair1330 pair1000 1000 pair_query1000.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair1000 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1330 pair1000 23 65 16 64 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query1330.permutations
    pair_query1000.permutations (row_hnum_of_cached_queries integerGrams directData pair1330 pair1000 1330 1000 16 1 8 7 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query1330
    pair_query1000 holo_map016 holo_dim1 holo_nums1 entry_holo1_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 16 64 65 32 1 20 39 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query1557 ordered_query4353 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0839 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 64 16 65 48 2 8 9 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query1605 ordered_query1137
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 16 64 23 48 2 18 19 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query4371 ordered_query4311 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0523 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 64 16 23 32 1 29 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
    ordered_query4419 ordered_query1095 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1190 (by decide +kernel) )) scalar057_01)

theorem coefficient_1330_1330 :
    rowColumnCheck integerGrams directData pair1330 1330 = true :=
  row_decoded_column integerGrams directData pair1330 pair1330 1330 pair_query1330.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair1330 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1330 pair1330 23 65 23 65 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query1330.permutations
    pair_query1330.permutations (row_hnum_of_cached_queries integerGrams directData pair1330 pair1330 1330 1330 16 1 8 8 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query1330
    pair_query1330 holo_map016 holo_dim1 holo_nums1 entry_holo1_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 23 65 65 0 0 23 65 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query1564 ordered_query4420 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1606 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 23 65 23 65 16 1 8 8 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query1606 ordered_query1606 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0328 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 23 65 23 16 1 18 18 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query4378 ordered_query4378 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0738 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 65 65 23 23 0 0 65 23 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query4420 ordered_query1564
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4378 (by decide +kernel) )) scalar057_06)

theorem coefficient_1330_1611 :
    rowColumnCheck integerGrams directData pair1330 1611 = true :=
  row_decoded_column integerGrams directData pair1330 pair1611 1611 pair_query1611.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair1611 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1330 pair1611 23 65 30 66 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query1330.permutations
    pair_query1611.permutations (row_hnum_of_cached_queries integerGrams directData pair1330 pair1611 1330 1611 16 1 8 9 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query1330
    pair_query1611 holo_map016 holo_dim1 holo_nums1 entry_holo1_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 30 66 65 2 1 20 39 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query1571 ordered_query4487 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0839 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 23 66 30 65 18 2 8 9 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query1607 ordered_query2075 First066Data.first066_mixed_map018
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 30 66 23 18 2 18 19 28 1 1 (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query4385 ordered_query4445 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 65 66 30 23 2 1 29 30 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query4421 ordered_query2033
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1190 (by decide +kernel) )) scalar057_01)

theorem coefficient_1330_1823 :
    rowColumnCheck integerGrams directData pair1330 1823 = true :=
  row_decoded_column integerGrams directData pair1330 pair1823 1823 pair_query1823.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair1823 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1330 pair1823 23 65 37 47 0 0 0 0 0 pair_query1330.permutations pair_query1823.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1330 pair1823 1330 1823 16 1 8 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1330 pair_query1823 holo_map016 holo_dim1 holo_nums1 entry_holo1_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    23 37 47 65 35 2 1 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1578 ordered_query3214 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 47 37 65 51 2 1 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1588 ordered_query2544 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 37 47 23 51 2 25 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4392 ordered_query3172
    First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 47 37 23 35 2 25 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4402 ordered_query2502 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) )) scalar065_10)

theorem coefficient_1330_1853 :
    rowColumnCheck integerGrams directData pair1330 1853 = true :=
  row_decoded_column integerGrams directData pair1330 pair1853 1853 pair_query1853.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair1853 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1330 pair1853 23 65 38 48 0 0 0 0 0 pair_query1330.permutations pair_query1853.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1330 pair1853 1330 1853 16 1 8 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1330 pair_query1853 holo_map016 holo_dim1 holo_nums1 entry_holo1_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    23 38 48 65 43 3 1 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1579 ordered_query3281 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0032 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 48 38 65 59 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1589 ordered_query2611 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 38 48 23 59 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4393 ordered_query3239 mixed_map059 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 48 38 23 43 3 17 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4403 ordered_query2569 mixed_map043
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) )) scalar065_10)

theorem coefficient_1330_1882 :
    rowColumnCheck integerGrams directData pair1330 1882 = true :=
  row_decoded_column integerGrams directData pair1330 pair1882 1882 pair_query1882.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair1882 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1330 pair1882 23 65 39 49 0 0 0 0 0 pair_query1330.permutations pair_query1882.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1330 pair1882 1330 1882 16 1 8 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1330 pair_query1882 holo_map016 holo_dim1 holo_nums1 entry_holo1_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    23 39 49 65 171 3 1 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1580 ordered_query3348 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0032 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 49 39 65 187 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1590 ordered_query2678 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 39 49 23 187 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4394 ordered_query3306 mixed_map187 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 49 39 23 171 3 17 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4404 ordered_query2636 mixed_map171
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) )) scalar065_10)

theorem coefficient_1330_1910 :
    rowColumnCheck integerGrams directData pair1330 1910 = true :=
  row_decoded_column integerGrams directData pair1330 pair1910 1910 pair_query1910.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair1910 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1330 pair1910 23 65 40 50 0 0 0 0 0 pair_query1330.permutations pair_query1910.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1330 pair1910 1330 1910 16 1 8 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1330 pair_query1910 holo_map016 holo_dim1 holo_nums1 entry_holo1_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    23 40 50 65 163 3 1 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1581 ordered_query3415 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0032 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 50 40 65 179 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1591 ordered_query2745 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 40 50 23 179 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4395 ordered_query3373 mixed_map179 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 50 40 23 163 3 17 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4405 ordered_query2703 mixed_map163
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) )) scalar065_10)

theorem coefficient_1330_1937 :
    rowColumnCheck integerGrams directData pair1330 1937 = true :=
  row_decoded_column integerGrams directData pair1330 pair1937 1937 pair_query1937.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair1937 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1330 pair1937 23 65 41 51 0 0 0 0 0 pair_query1330.permutations pair_query1937.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1330 pair1937 1330 1937 16 1 8 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1330 pair_query1937 holo_map016 holo_dim1 holo_nums1 entry_holo1_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    23 41 51 65 39 3 1 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1582 ordered_query3482 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0032 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 51 41 65 55 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1592 ordered_query2812 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 41 51 23 55 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4396 ordered_query3440 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 51 41 23 39 3 17 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4406 ordered_query2770 mixed_map039
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) )) scalar065_10)

theorem coefficient_1330_1963 :
    rowColumnCheck integerGrams directData pair1330 1963 = true :=
  row_decoded_column integerGrams directData pair1330 pair1963 1963 pair_query1963.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair1963 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1330 pair1963 23 65 42 52 0 0 0 0 0 pair_query1330.permutations pair_query1963.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1330 pair1963 1330 1963 16 1 8 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1330 pair_query1963 holo_map016 holo_dim1 holo_nums1 entry_holo1_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    23 42 52 65 103 3 1 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1583 ordered_query3549 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0032 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 52 42 65 119 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1593 ordered_query2879 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 42 52 23 119 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4397 ordered_query3507 mixed_map119 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 52 42 23 103 3 17 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4407 ordered_query2837 mixed_map103
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) )) scalar065_10)

theorem coefficient_1330_1988 :
    rowColumnCheck integerGrams directData pair1330 1988 = true :=
  row_decoded_column integerGrams directData pair1330 pair1988 1988 pair_query1988.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair1988 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1330 pair1988 23 65 43 53 0 0 0 0 0 pair_query1330.permutations pair_query1988.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1330 pair1988 1330 1988 16 1 8 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1330 pair_query1988 holo_map016 holo_dim1 holo_nums1 entry_holo1_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    23 43 53 65 99 3 1 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1584 ordered_query3616 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0032 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 53 43 65 115 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1594 ordered_query2946 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 43 53 23 115 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4398 ordered_query3574 mixed_map115 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 53 43 23 99 3 17 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4408 ordered_query2904 mixed_map099
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) )) scalar065_10)

theorem coefficient_1330_2012 :
    rowColumnCheck integerGrams directData pair1330 2012 = true :=
  row_decoded_column integerGrams directData pair1330 pair2012 2012 pair_query2012.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair2012 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1330 pair2012 23 65 44 54 0 0 0 0 0 pair_query1330.permutations pair_query2012.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1330 pair2012 1330 2012 16 1 8 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1330 pair_query2012 holo_map016 holo_dim1 holo_nums1 entry_holo1_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    23 44 54 65 33 2 8 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1585 ordered_query3683 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0247
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 54 44 65 49 2 8 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1595 ordered_query3013 First066Data.first066_mixed_map049
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 44 54 23 49 2 26 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query4399 ordered_query3641 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 54
    44 23 33 2 26 19 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4409 ordered_query2971 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel)
    )) scalar065_10)

theorem coefficient_1330_2035 :
    rowColumnCheck integerGrams directData pair1330 2035 = true :=
  row_decoded_column integerGrams directData pair1330 pair2035 2035 pair_query2035.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair2035 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1330 pair2035 23 65 45 55 0 0 0 0 0 pair_query1330.permutations pair_query2035.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1330 pair2035 1330 2035 16 1 8 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1330 pair_query2035 holo_map016 holo_dim1 holo_nums1 entry_holo1_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    23 45 55 65 1 1 8 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1586 ordered_query3750 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0348 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 55 45 65 17 1 8 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1596 ordered_query3080 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 45 55 23 17 1 38 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4400 ordered_query3708
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1538 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 55 45 23 1 1 38 18 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4410 ordered_query3038 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1538 (by decide +kernel) )) scalar065_10)

theorem coefficient_1330_2057 :
    rowColumnCheck integerGrams directData pair1330 2057 = true :=
  row_decoded_column integerGrams directData pair1330 pair2057 2057 pair_query2057.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair2057 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1330 pair2057 23 65 46 56 0 0 0 0 0 pair_query1330.permutations pair_query2057.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1330 pair2057 1330 2057 16 1 8 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1330 pair_query2057 holo_map016 holo_dim1 holo_nums1 entry_holo1_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    23 46 56 65 3 2 8 23 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1587 ordered_query3817 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0247 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 56 46 65 19 2 8 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1597 ordered_query3147 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 46 56 23 19 2 26 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4401 ordered_query3775
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 56 46 23 3 2 26 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4411 ordered_query3105 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) )) scalar065_10)

theorem coefficient_1331_0064 :
    rowColumnCheck integerGrams directData pair1331 64 = true :=
  row_decoded_column integerGrams directData pair1331 pair0064 64 pair_query0064.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1331 pair0064 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1331 pair0064 23 66 0 64 0 0 0 0 0 pair_query1331.permutations pair_query0064.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1331 pair0064 1331 64 18 2 8 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1331 pair_query0064 holo_map018 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 0 64
    66 34 1 10 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1541 ordered_query4354 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0429 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 64 0 66 48 2 8 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1605 ordered_query0066 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 0 64 23 48 2 17 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4422 ordered_query4311
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 64 0 23 34 1 39 0 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4486 ordered_query0023 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1560 (by decide +kernel) )) scalar065_10)

theorem coefficient_1331_0993 :
    rowColumnCheck integerGrams directData pair1331 993 = true :=
  row_decoded_column integerGrams directData pair1331 pair0993 993 pair_query0993.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1331 pair0993 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1331 pair0993 23 66 16 57 0 0 0 0 0 pair_query1331.permutations pair_query0993.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1331 pair0993 1331 993 18 2 8 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1331 pair_query0993 holo_map018 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 16
    57 66 32 1 20 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1557 ordered_query3885 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0809 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 57 16 66 50 2 1 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1598 ordered_query1138 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 16 57 23 50 2 19 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4438 ordered_query3842
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 57 16 23 32 1 19 30 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query4479 ordered_query1095 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0790 (by decide +kernel) )) scalar065_10)

theorem coefficient_1331_1044 :
    rowColumnCheck integerGrams directData pair1331 1044 = true :=
  row_decoded_column integerGrams directData pair1331 pair1044 1044 pair_query1044.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1331 pair1044 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1331 pair1044 23 66 17 58 0 0 0 0 0 pair_query1331.permutations pair_query1044.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1331 pair1044 1331 1044 18 2 8 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1331 pair_query1044 holo_map018 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 17
    58 66 40 2 20 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1558 ordered_query3952 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0567 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 58 17 66 58 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1599 ordered_query1205 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 17 58 23 58 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4439 ordered_query3909
    First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 58 17 23 40 2 16 25 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4480 ordered_query1162 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0473 (by decide +kernel) )) scalar065_10)

theorem coefficient_1331_1094 :
    rowColumnCheck integerGrams directData pair1331 1094 = true :=
  row_decoded_column integerGrams directData pair1331 pair1094 1094 pair_query1094.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1331 pair1094 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1331 pair1094 23 66 18 59 0 0 0 0 0 pair_query1331.permutations pair_query1094.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1331 pair1094 1331 1094 18 2 8 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1331 pair_query1094 holo_map018 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 18
    59 66 168 2 20 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1559 ordered_query4019 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0567 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 59 18 66 186 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1600 ordered_query1272 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 18 59 23 186 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4440 ordered_query3976
    First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 59 18 23 168 2 16 25 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4481 ordered_query1229 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0473 (by decide +kernel) )) scalar065_10)

theorem coefficient_1331_1143 :
    rowColumnCheck integerGrams directData pair1331 1143 = true :=
  row_decoded_column integerGrams directData pair1331 pair1143 1143 pair_query1143.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1331 pair1143 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1331 pair1143 23 66 19 60 0 0 0 0 0 pair_query1331.permutations pair_query1143.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1331 pair1143 1331 1143 18 2 8 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1331 pair_query1143 holo_map018 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 19
    60 66 160 2 20 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1560 ordered_query4086 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0567 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 60 19 66 178 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1601 ordered_query1339 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 19 60 23 178 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4441 ordered_query4043
    First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 60 19 23 160 2 16 25 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4482 ordered_query1296 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0473 (by decide +kernel) )) scalar065_10)

theorem coefficient_1331_1191 :
    rowColumnCheck integerGrams directData pair1331 1191 = true :=
  row_decoded_column integerGrams directData pair1331 pair1191 1191 pair_query1191.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1331 pair1191 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1331 pair1191 23 66 20 61 0 0 0 0 0 pair_query1331.permutations pair_query1191.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1331 pair1191 1331 1191 18 2 8 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1331 pair_query1191 holo_map018 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 20
    61 66 36 2 20 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1561 ordered_query4153 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0567 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 61 20 66 54 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1602 ordered_query1406 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 20 61 23 54 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4442 ordered_query4110
    First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 61 20 23 36 2 16 25 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4483 ordered_query1363 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0473 (by decide +kernel) )) scalar065_10)

theorem coefficient_1331_1238 :
    rowColumnCheck integerGrams directData pair1331 1238 = true :=
  row_decoded_column integerGrams directData pair1331 pair1238 1238 pair_query1238.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1331 pair1238 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1331 pair1238 23 66 21 62 0 0 0 0 0 pair_query1331.permutations pair_query1238.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1331 pair1238 1331 1238 18 2 8 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1331 pair_query1238 holo_map018 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 21
    62 66 100 2 20 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1562 ordered_query4220 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0567 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 62 21 66 118 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1603 ordered_query1473 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 21 62 23 118 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4443 ordered_query4177
    First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 62 21 23 100 2 16 25 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4484 ordered_query1430 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0473 (by decide +kernel) )) scalar065_10)

theorem coefficient_1331_1284 :
    rowColumnCheck integerGrams directData pair1331 1284 = true :=
  row_decoded_column integerGrams directData pair1331 pair1284 1284 pair_query1284.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1331 pair1284 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1331 pair1284 23 66 22 63 0 0 0 0 0 pair_query1331.permutations pair_query1284.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1331 pair1284 1331 1284 18 2 8 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1331 pair_query1284 holo_map018 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 22
    63 66 96 2 20 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1563 ordered_query4287 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0567 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 63 22 66 114 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1604 ordered_query1540 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 22 63 23 114 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4444 ordered_query4244
    First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 63 22 23 96 2 16 25 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4485 ordered_query1497 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0473 (by decide +kernel) )) scalar065_10)

theorem coefficient_1331_1331 :
    rowColumnCheck integerGrams directData pair1331 1331 = true :=
  row_decoded_column integerGrams directData pair1331 pair1331 1331 pair_query1331.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1331 pair1331 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1331 pair1331 23 66 23 66 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query1331.permutations
    pair_query1331.permutations (row_hnum_of_cached_queries integerGrams directData pair1331 pair1331 1331 1331 18 2 8 8 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query1331
    pair_query1331 holo_map018 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 23 66 66 0 0 23 66 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query1564 ordered_query4488 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1607 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 23 66 23 66 18 2 8 8 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query1607 ordered_query1607 First066Data.first066_mixed_map018
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 23 66 23 18 2 19 19 28 1 1 63741653052967504025033587965
    63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query4445 ordered_query4445 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 66 23 23 0 0 66 23 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query4488 ordered_query1564
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4445 (by decide +kernel) )) scalar047_03)

theorem coefficient_1331_1610 :
    rowColumnCheck integerGrams directData pair1331 1610 = true :=
  row_decoded_column integerGrams directData pair1331 pair1610 1610 pair_query1610.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1331 pair1610 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1331 pair1610 23 66 30 65 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query1331.permutations
    pair_query1610.permutations (row_hnum_of_cached_queries integerGrams directData pair1331 pair1610 1331 1610 18 2 8 9 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query1331
    pair_query1610 holo_map018 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 30 65 66 2 1 20 29 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query1571 ordered_query4421 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0829 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 23 65 30 66 16 1 8 9 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query1606 ordered_query2076 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0329 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 30 65 23 16 1 19 18 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query4452 ordered_query4378 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0778 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 65 30 23 2 1 39 30 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query4487 ordered_query2033
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1590 (by decide +kernel) )) scalar030_02)

theorem coefficient_1331_1830 :
    rowColumnCheck integerGrams directData pair1331 1830 = true :=
  row_decoded_column integerGrams directData pair1331 pair1830 1830 pair_query1830.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1331 pair1830 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1331
    pair1830 23 66 37 54 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query1331.permutations pair_query1830.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1331 pair1830 1331 1830 18 2 8 11 14 1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query1331 pair_query1830 holo_map018
    holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 37 54 66 35 2 1 22 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query1578 ordered_query3684 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 54
    37 66 49 2 8 20 28 (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query1595 ordered_query2545 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 37 54 23 49 2 25 19 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675
    IntegerQuarticData.mixed2 ordered_query4459 ordered_query3641 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 54 37 23 35 2 27 10 28 (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query4476 ordered_query2502 First066Data.first066_mixed_map035
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0766 (by decide +kernel) )) scalar047_01)

theorem coefficient_1331_2005 :
    rowColumnCheck integerGrams directData pair1331 2005 = true :=
  row_decoded_column integerGrams directData pair1331 pair2005 2005 pair_query2005.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1331 pair2005 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1331 pair2005 23 66 44 47 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query1331.permutations
    pair_query2005.permutations (row_hnum_of_cached_queries integerGrams directData pair1331 pair2005 1331 2005 18 2 8 10 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query1331
    pair_query2005 holo_map018 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 44 47 66 33 2 8 20 28 (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165)
    IntegerQuarticData.mixed2 ordered_query1585 ordered_query3215 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 23 47 44 66 51 2 1 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query1588 ordered_query3014 First066Data.first066_mixed_map051
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 44 47 23 51 2 27 10 28 1 1 (-8754044484232528676503037730)
    (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query4466 ordered_query3172 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0766 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 47 44 23 33 2 25 19 28 1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query4469 ordered_query2971
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) )) scalar030_00)

theorem coefficient_1331_2036 :
    rowColumnCheck integerGrams directData pair1331 2036 = true :=
  row_decoded_column integerGrams directData pair1331 pair2036 2036 pair_query2036.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1331 pair2036 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1331 pair2036 23 66 45 56 0 0 0 0 0 pair_query1331.permutations pair_query2036.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1331 pair2036 1331 2036 18 2 8 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1331 pair_query2036 holo_map018 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    23 45 56 66 1 1 8 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1586 ordered_query3818 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0349 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 56 45 66 19 2 8 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1597 ordered_query3081 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 45 56 23 19 2 27 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4467 ordered_query3775
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 56 45 23 1 1 39 18 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4478 ordered_query3038 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1578 (by decide +kernel) )) scalar065_10)

theorem coefficient_1331_2056 :
    rowColumnCheck integerGrams directData pair1331 2056 = true :=
  row_decoded_column integerGrams directData pair1331 pair2056 2056 pair_query2056.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1331 pair2056 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1331 pair2056 23 66 46 55 0 0 0 0 0 pair_query1331.permutations pair_query2056.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1331 pair2056 1331 2056 18 2 8 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1331 pair_query2056 holo_map018 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    23 46 55 66 3 2 8 22 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1587 ordered_query3751 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 55 46 66 17 1 8 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1596 ordered_query3148 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 46 55 23 17 1 39 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4468 ordered_query3708
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1578 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 55 46 23 3 2 27 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4477 ordered_query3105 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
