/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First014/Proofs/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First014/Proofs/ColumnBatches/Batch002.coefficient_0855_2112
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0855_2112 :
    rowColumnCheck integerGrams directData pair0855 2112 = true :=
  row_decoded_column integerGrams directData pair0855 pair2112 2112 pair_query2112.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0855 pair2112 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0855 pair2112 14 22 49 54 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0855.permutations
    pair_query2112.permutations (row_hnum_of_cached_queries integerGrams directData pair0855 pair2112 855 2112 138 2 4 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0855
    pair_query2112 holo_map138 holo_dim2 holo_nums2 entry_holo2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 49 54 22 81 2 3 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0987 ordered_query3640 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    54 49 22 219 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0992 ordered_query3305 mixed_map219 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 49 54 14 219 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1523
    ordered_query3632 mixed_map219 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 54 49 14 81 2 5 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1528 ordered_query3297 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0152
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0855_2247 :
    rowColumnCheck integerGrams directData pair0855 2247 = true :=
  row_decoded_column integerGrams directData pair0855 pair2247 2247 pair_query2247.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0855 pair2247 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0855 pair2247 14 22 59 64 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0855.permutations
    pair_query2247.permutations (row_hnum_of_cached_queries integerGrams directData pair0855 pair2247 855 2247 138 2 4 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0855
    pair_query2247 holo_map138 holo_dim2 holo_nums2 entry_holo2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 59 64 22 80 2 3 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0997 ordered_query4310 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0098 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 14 64 59 22 218 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1002 ordered_query3975 mixed_map218 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 59 64 14 218 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query1533 ordered_query4302 mixed_map218 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    64 59 14 80 2 5 12 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1538 ordered_query3967 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0152 (by decide +kernel) )) scalar063_05)

theorem coefficient_0856_0160 :
    rowColumnCheck integerGrams directData pair0856 160 = true :=
  row_decoded_column integerGrams directData pair0856 pair0160 160 pair_query0160.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0856 pair0160 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0856
    pair0160 14 23 2 29 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0856.permutations pair_query0160.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0856 pair0160 856 160 234 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0856 pair_query0160 holo_map234
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 2 29 23 64 1 12 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0940 ordered_query1966 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 29 2 23 170 2 4 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0967 ordered_query0157 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0113 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 23 2 29 14 170 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1543 ordered_query1957 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 29 2 14 64 1 5 2 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1570 ordered_query0148 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0202 (by decide +kernel) )) scalar036_02)

theorem coefficient_0856_0409 :
    rowColumnCheck integerGrams directData pair0856 409 = true :=
  row_decoded_column integerGrams directData pair0856 pair0409 409 pair_query0409.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0856 pair0409 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0856 pair0409 14 23 6 28 0 0 0 0 0 pair_query0856.permutations pair_query0409.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0856 pair0409 856 409 234 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0856 pair_query0409 holo_map234 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 6
    28 23 68 1 32 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0944 ordered_query1899 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1295 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 28 6 23 174 3 6 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0966 ordered_query0425 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 6 28 14 174 3 7 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1547 ordered_query1890 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 28 6 14 68 1 5 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1569 ordered_query0416 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0222 (by decide +kernel) )) scalar065_10)

theorem coefficient_0856_0642 :
    rowColumnCheck integerGrams directData pair0856 642 = true :=
  row_decoded_column integerGrams directData pair0856 pair0642 642 pair_query0642.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0856 pair0642 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0856 pair0642 14 23 10 27 0 0 0 0 0 pair_query0856.permutations pair_query0642.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0856 pair0642 856 642 234 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0856 pair_query0642 holo_map234 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    10 27 23 4 1 32 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0948 ordered_query1832 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1295 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 27 10 23 238 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0965 ordered_query0693 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 10 27 14 238 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1551 ordered_query1823 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 27 10 14 4 1 5 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1568 ordered_query0684 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0222 (by decide +kernel) )) scalar065_10)

theorem coefficient_0856_0751 :
    rowColumnCheck integerGrams directData pair0856 751 = true :=
  row_decoded_column integerGrams directData pair0856 pair0751 751 pair_query0751.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0856 pair0751 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0856
    pair0751 14 23 12 25 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0856.permutations pair_query0751.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0856 pair0751 856 751 234 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0856 pair_query0751 holo_map234
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 12 25 23 136 1 13 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0950 ordered_query1698 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0535 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 25 12 23 98 2 3 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0963 ordered_query0827 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0085 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 23 12 25 14 98 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1553 ordered_query1689 mixed_map098
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 25 12 14 136 1 5 3 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1566 ordered_query0818 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0203 (by decide +kernel) )) scalar036_02)

theorem coefficient_0856_0806 :
    rowColumnCheck integerGrams directData pair0856 806 = true :=
  row_decoded_column integerGrams directData pair0856 pair0806 806 pair_query0806.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0856 pair0806 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0856 pair0806 14 23 13 26 0 0 0 0 0 pair_query0856.permutations pair_query0806.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0856 pair0806 856 806 234 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0856 pair_query0806 holo_map234 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    13 26 23 128 1 23 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0951 ordered_query1765 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0935 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 26 13 23 106 3 3 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0964 ordered_query0894 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 13 26 14 106 3 7 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1554 ordered_query1756 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 26 13 14 128 1 5 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1567 ordered_query0885
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0233 (by decide +kernel) )) scalar065_10)

theorem coefficient_0856_0856 :
    rowColumnCheck integerGrams directData pair0856 856 = true :=
  row_decoded_column integerGrams directData pair0856 pair0856 856 pair_query0856.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0856 pair0856 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0856 pair0856 14 23 14 23 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0856.permutations
    pair_query0856.permutations (row_hnum_of_cached_queries integerGrams directData pair0856 pair0856 856 856 234 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0856
    pair_query0856 holo_map234 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 23 23 0 0 14 23 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0952 ordered_query1564 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0961 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 14 23 14 23 234 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0961 ordered_query0961 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 14 23 14 234 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query1555 ordered_query1555 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23
    23 14 14 0 0 23 14 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1564 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1555 (by decide +kernel) )) scalar036_03)

theorem coefficient_0856_0909 :
    rowColumnCheck integerGrams directData pair0856 909 = true :=
  row_decoded_column integerGrams directData pair0856 pair0909 909 pair_query0909.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0856 pair0909 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0856 pair0909 14 23 15 24 0 0 0 0 0 pair_query0856.permutations pair_query0909.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0856 pair0909 856 909 234 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0856 pair_query0909 holo_map234 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    15 24 23 8 1 23 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0953 ordered_query1631 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0935 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 24 15 23 226 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0962 ordered_query1028 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 15 24 14 226 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1556 ordered_query1622 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 24 15 14 8 1 5 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1565 ordered_query1019 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0233 (by decide +kernel) )) scalar065_10)

theorem coefficient_0856_1071 :
    rowColumnCheck integerGrams directData pair0856 1071 = true :=
  row_decoded_column integerGrams directData pair0856 pair1071 1071 pair_query1071.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0856 pair1071 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0856 pair1071 14 23 18 36 0 0 0 0 0 pair_query0856.permutations pair_query1071.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0856 pair1071 856 1071 234 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0856 pair_query1071 holo_map234 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    18 36 23 66 2 3 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0956 ordered_query2435 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 36 18 23 168 2 4 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0974 ordered_query1229 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 18 36 14 168 2 20 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1559 ordered_query2426
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 36 18 14 66 2 20 12 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1577 ordered_query1220 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) )) scalar065_10)

theorem coefficient_0856_1253 :
    rowColumnCheck integerGrams directData pair0856 1253 = true :=
  row_decoded_column integerGrams directData pair0856 pair1253 1253 pair_query1253.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0856 pair1253 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0856 pair1253 14 23 22 32 0 0 0 0 0 pair_query0856.permutations pair_query1253.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0856 pair1253 856 1253 234 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0856 pair_query1253 holo_map234 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    22 32 23 138 2 4 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0960 ordered_query2167 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 32 22 23 96 2 3 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0970 ordered_query1497 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 22 32 14 96 2 20 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1563 ordered_query2158
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 32 22 14 138 2 20 13 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1573 ordered_query1488 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) )) scalar065_10)

theorem coefficient_0857_0224 :
    rowColumnCheck integerGrams directData pair0857 224 = true :=
  row_decoded_column integerGrams directData pair0857 pair0224 224 pair_query0224.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0857 pair0224 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0857 pair0224 14 24 3 29 0 0 0 0 0 pair_query0857.permutations pair_query0224.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0857 pair0224 857 224 226 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0857 pair_query0224 holo_map226 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 3
    29 24 72 2 18 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0941 ordered_query1967 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 29 3 24 170 2 4 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0967 ordered_query0225 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 3 29 14 170 2 18 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1611 ordered_query1957 mixed_map170 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 29 3 14 72 2 3 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1637 ordered_query0215 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0093 (by decide +kernel) )) scalar065_10)

theorem coefficient_0857_0469 :
    rowColumnCheck integerGrams directData pair0857 469 = true :=
  row_decoded_column integerGrams directData pair0857 pair0469 469 pair_query0469.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0857 pair0469 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0857 pair0469 14 24 7 28 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0857.permutations
    pair_query0469.permutations (row_hnum_of_cached_queries integerGrams directData pair0857 pair0469 857 469 226 3 3 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0857
    pair_query0469 holo_map226 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 7 28 24 76 2 26 12 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0945 ordered_query1900 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    28 7 24 174 3 6 4 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0966 ordered_query0493 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 7 28 14 174 3 9 12 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1615
    ordered_query1890 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 28 7 14 76 2 3 23 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1636 ordered_query0483 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0107
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0857_0698 :
    rowColumnCheck integerGrams directData pair0857 698 = true :=
  row_decoded_column integerGrams directData pair0857 pair0698 698 pair_query0698.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0857 pair0698 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0857
    pair0698 14 24 11 27 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0857.permutations pair_query0698.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0857 pair0698 857 698 226 3 3 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0857 pair_query0698
    holo_map226 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 11 27 24 12 2 26 12 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0949 ordered_query1833 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    27 11 24 238 3 6 4 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0965 ordered_query0761 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 11 27 14 238 3 9 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1619
    ordered_query1823 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 27 11 14 12 2 3 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1635 ordered_query0751 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0107
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0857_0752 :
    rowColumnCheck integerGrams directData pair0857 752 = true :=
  row_decoded_column integerGrams directData pair0857 pair0752 752 pair_query0752.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0857 pair0752 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0857 pair0752 14 24 12 26 0 0 0 0 0 pair_query0857.permutations pair_query0752.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0857 pair0752 857 752 226 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0857 pair_query0752 holo_map226 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    12 26 24 136 1 13 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0950 ordered_query1766 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0555 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 26 12 24 106 3 3 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0964 ordered_query0828 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 12 26 14 106 3 8 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1620 ordered_query1756 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 26 12 14 136 1 25 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1634 ordered_query0818
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1003 (by decide +kernel) )) scalar065_10)

theorem coefficient_0857_0805 :
    rowColumnCheck integerGrams directData pair0857 805 = true :=
  row_decoded_column integerGrams directData pair0857 pair0805 805 pair_query0805.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0857 pair0805 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0857
    pair0805 14 24 13 25 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0857.permutations pair_query0805.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0857 pair0805 857 805 226 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0857 pair_query0805
    holo_map226 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 13 25 24 128 1 23 25 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0951 ordered_query1699 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0945 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    25 13 24 98 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0963 ordered_query0895 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 13 25 14 98 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1621
    ordered_query1689 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 25 13 14 128 1 35 33 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1633 ordered_query0885 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1433
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0857_0857 :
    rowColumnCheck integerGrams directData pair0857 857 = true :=
  row_decoded_column integerGrams directData pair0857 pair0857 857 pair_query0857.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0857 pair0857 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0857
    pair0857 14 24 14 24 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0857.permutations pair_query0857.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0857 pair0857 857 857 226 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0857 pair_query0857 holo_map226
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 24 24 0 0 14 24 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0952 ordered_query1632 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0962 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 24
    14 24 226 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0962 ordered_query0962 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 14 24 14 226 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1622
    ordered_query1622 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 24 14 14 0 0 24 14 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1632 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1622 (by decide +kernel) )) scalar056_13)

theorem coefficient_0857_0908 :
    rowColumnCheck integerGrams directData pair0857 908 = true :=
  row_decoded_column integerGrams directData pair0857 pair0908 908 pair_query0908.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0857 pair0908 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0857 pair0908 14 24 15 23 0 0 0 0 0 pair_query0857.permutations pair_query0908.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0857 pair0908 857 908 226 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0857 pair_query0908 holo_map226 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    15 23 24 8 1 23 5 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0953 ordered_query1565 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0925 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 23 15 24 234 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0961 ordered_query1029 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 15 23 14 234 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1623 ordered_query1555 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 23 15 14 8 1 15 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1631 ordered_query1019 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0633 (by decide +kernel) )) scalar065_10)

theorem coefficient_0857_1119 :
    rowColumnCheck integerGrams directData pair0857 1119 = true :=
  row_decoded_column integerGrams directData pair0857 pair1119 1119 pair_query1119.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0857 pair1119 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0857 pair1119 14 24 19 36 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0857.permutations
    pair_query1119.permutations (row_hnum_of_cached_queries integerGrams directData pair0857 pair1119 857 1119 226 3 3 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0857
    pair_query1119 holo_map226 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 19 36 24 74 3 3 17 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0957 ordered_query2436 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    36 19 24 168 2 4 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0974 ordered_query1297 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 19 36 14 168 2 22 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1627 ordered_query2426 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 24 36 19 14 74 3 14 10 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1644 ordered_query1287 mixed_map074 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) )) scalar056_01)

theorem coefficient_0857_1254 :
    rowColumnCheck integerGrams directData pair0857 1254 = true :=
  row_decoded_column integerGrams directData pair0857 pair1254 1254 pair_query1254.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0857 pair1254 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0857
    pair1254 14 24 22 33 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0857.permutations pair_query1254.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0857 pair1254 857 1254 226 3 3 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0857 pair_query1254
    holo_map226 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 22 33 24 138 2 4 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0960 ordered_query2235 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    33 22 24 104 3 3 17 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0971 ordered_query1498 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 22 33 14 104 3 14 10 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1630
    ordered_query2225 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 33 22 14 138 2 22 13 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1641 ordered_query1488 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0858_0029 :
    rowColumnCheck integerGrams directData pair0858 29 = true :=
  row_decoded_column integerGrams directData pair0858 pair0029 29 pair_query0029.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0858 pair0029 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0858 pair0029 14 25 0 29 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0858.permutations
    pair_query0029.permutations (row_hnum_of_cached_queries integerGrams directData pair0858 pair0029 858 29 98 2 3 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0858
    pair_query0029 holo_map098 holo_dim2 holo_nums2 entry_holo2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 0 29 25 200 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0938 ordered_query1968 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    29 0 25 170 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0967 ordered_query0025 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 0 29 14 170 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query1675
    ordered_query1957 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 29 0 14 200 2 3 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1704 ordered_query0014 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0084
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0858_0286 :
    rowColumnCheck integerGrams directData pair0858 286 = true :=
  row_decoded_column integerGrams directData pair0858 pair0286 286 pair_query0286.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0858 pair0286 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0858 pair0286 14 25 4 28 0 0 0 0 0 pair_query0858.permutations pair_query0286.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0858 pair0286 858 286 98 2 3 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0858 pair_query0286 holo_map098 holo_dim2 holo_nums2 entry_holo2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 4
    28 25 204 2 25 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0942 ordered_query1901 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 28 4 25 174 3 6 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0966 ordered_query0293 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 4 28 14 174 3 8 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1679 ordered_query1890 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 28 4 14 204 2 3 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1703 ordered_query0282 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0104 (by decide +kernel) )) scalar065_10)

theorem coefficient_0858_0527 :
    rowColumnCheck integerGrams directData pair0858 527 = true :=
  row_decoded_column integerGrams directData pair0858 pair0527 527 pair_query0527.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0858 pair0527 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0858 pair0527 14 25 8 27 0 0 0 0 0 pair_query0858.permutations pair_query0527.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0858 pair0527 858 527 98 2 3 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0858 pair_query0527 holo_map098 holo_dim2 holo_nums2 entry_holo2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 8
    27 25 140 2 25 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0946 ordered_query1834 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 27 8 25 238 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0965 ordered_query0561 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 8 27 14 238 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1683 ordered_query1823 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 27 8 14 140 2 3 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1702 ordered_query0550 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0104 (by decide +kernel) )) scalar065_10)

theorem coefficient_0858_0749 :
    rowColumnCheck integerGrams directData pair0858 749 = true :=
  row_decoded_column integerGrams directData pair0858 pair0749 749 pair_query0749.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0858 pair0749 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0858 pair0749 14 25 12 23 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0858.permutations
    pair_query0749.permutations (row_hnum_of_cached_queries integerGrams directData pair0858 pair0749 858 749 98 2 3 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0858
    pair_query0749 holo_map098 holo_dim2 holo_nums2 entry_holo2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 12 23 25 136 1 13 5 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0950 ordered_query1566 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0525 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    23 12 25 234 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0961 ordered_query0829 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 12 23 14 234 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1687
    ordered_query1555 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 23 12 14 136 1 15 3 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1698 ordered_query0818 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0603
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0858_0804 :
    rowColumnCheck integerGrams directData pair0858 804 = true :=
  row_decoded_column integerGrams directData pair0858 pair0804 804 pair_query0804.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0858 pair0804 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0858 pair0804 14 25 13 24 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0858.permutations
    pair_query0804.permutations (row_hnum_of_cached_queries integerGrams directData pair0858 pair0804 858 804 98 2 3 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0858
    pair_query0804 holo_map098 holo_dim2 holo_nums2 entry_holo2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 13 24 25 128 1 23 35 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0951 ordered_query1633 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0955 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 24 13 25 226 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0962 ordered_query0896 mixed_map226
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 13 24 14 226 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1688 ordered_query1622 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 25 24 13 14 128 1 25 33 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1699 ordered_query0885 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1033 (by decide +kernel) )) scalar063_00)

theorem coefficient_0858_0858 :
    rowColumnCheck integerGrams directData pair0858 858 = true :=
  row_decoded_column integerGrams directData pair0858 pair0858 858 pair_query0858.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0858 pair0858 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0858
    pair0858 14 25 14 25 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0858.permutations pair_query0858.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0858 pair0858 858 858 98 2 3 3 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0858 pair_query0858 holo_map098 holo_dim2
    holo_nums2 entry_holo2_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 25 25 0 0 14 25 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0952
    ordered_query1700 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0963 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 25 14 25 98 2 3 3 28
    1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0963 ordered_query0963 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0087
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 14 25 14 98 2 12 12 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1689 ordered_query1689
    mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 25 14 14 0 0 25 14 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1700 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1689 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0858_0911 :
    rowColumnCheck integerGrams directData pair0858 911 = true :=
  row_decoded_column integerGrams directData pair0858 pair0911 911 pair_query0911.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0858 pair0911 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0858 pair0911 14 25 15 26 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0858.permutations
    pair_query0911.permutations (row_hnum_of_cached_queries integerGrams directData pair0858 pair0911 858 911 98 2 3 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0858
    pair_query0911 holo_map098 holo_dim2 holo_nums2 entry_holo2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 15 26 25 8 1 23 35 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0953 ordered_query1767 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0955 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    26 15 25 106 3 3 4 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0964 ordered_query1030 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 15 26 14 106 3 9 10 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1690
    ordered_query1756 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 26 15 14 8 1 25 33 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1701 ordered_query1019 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1033
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0858_0972 :
    rowColumnCheck integerGrams directData pair0858 972 = true :=
  row_decoded_column integerGrams directData pair0858 pair0972 972 pair_query0972.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0858 pair0972 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0858 pair0972 14 25 16 36 0 0 0 0 0 pair_query0858.permutations pair_query0972.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0858 pair0972 858 972 98 2 3 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0858 pair_query0972 holo_map098 holo_dim2 holo_nums2 entry_holo2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    16 36 25 202 3 2 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0954 ordered_query2437 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 36 16 25 168 2 4 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0974 ordered_query1097 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 16 36 14 168 2 21 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1691 ordered_query2426
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 36 16 14 202 3 14 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1711 ordered_query1086 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_0858_1165 :
    rowColumnCheck integerGrams directData pair0858 1165 = true :=
  row_decoded_column integerGrams directData pair0858 pair1165 1165 pair_query1165.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0858 pair1165 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0858
    pair1165 14 25 20 35 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0858.permutations pair_query1165.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0858 pair1165 858 1165 98 2 3 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0858 pair_query1165 holo_map098 holo_dim2
    holo_nums2 entry_holo2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 20 35 25 206 3 6 17 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0958 ordered_query2370 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 35 20 25 172 3 6 17 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0973 ordered_query1365 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 20 35 14 172 3 14 12 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1695 ordered_query2359
    mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 35 20 14 206 3 14 12 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1710 ordered_query1354 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0858_1210 :
    rowColumnCheck integerGrams directData pair0858 1210 = true :=
  row_decoded_column integerGrams directData pair0858 pair1210 1210 pair_query1210.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0858 pair1210 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0858 pair1210 14 25 21 34 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0858.permutations
    pair_query1210.permutations (row_hnum_of_cached_queries integerGrams directData pair0858 pair1210 858 1210 98 2 3 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0858
    pair_query1210 holo_map098 holo_dim2 holo_nums2 entry_holo2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 21 34 25 142 3 6 17 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0959 ordered_query2303 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    34 21 25 236 3 6 17 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0972 ordered_query1432 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 21 34 14 236 3 14 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1696 ordered_query2292 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25
    34 21 14 142 3 14 12 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1709 ordered_query1421 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0264 (by decide +kernel) )) scalar063_02)

theorem coefficient_0858_1251 :
    rowColumnCheck integerGrams directData pair0858 1251 = true :=
  row_decoded_column integerGrams directData pair0858 pair1251 1251 pair_query1251.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0858 pair1251 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0858 pair1251 14 25 22 30 0 0 0 0 0 pair_query0858.permutations pair_query1251.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0858 pair1251 858 1251 98 2 3 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0858 pair_query1251 holo_map098 holo_dim2 holo_nums2 entry_holo2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    22 30 25 138 2 4 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0960 ordered_query2035 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 30 22 25 232 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0968 ordered_query1499 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 22 30 14 232 3 14 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1697 ordered_query2024 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 30 22 14 138 2 21 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1705 ordered_query1488 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) )) scalar065_10)

theorem coefficient_0858_1980 :
    rowColumnCheck integerGrams directData pair0858 1980 = true :=
  row_decoded_column integerGrams directData pair0858 pair1980 1980 pair_query1980.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0858 pair1980 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0858 pair1980 14 25 43 45 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0858.permutations
    pair_query1980.permutations (row_hnum_of_cached_queries integerGrams directData pair0858 pair1980 858 1980 98 2 3 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0858
    pair_query1980 holo_map098 holo_dim2 holo_nums2 entry_holo2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 43 45 25 137 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0981 ordered_query3040 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    45 43 25 235 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0983 ordered_query2906 mixed_map235 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 43 45 14 235 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1718
    ordered_query3029 mixed_map235 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 45 43 14 137 2 6 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1720 ordered_query2895 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0181
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0858_2175 :
    rowColumnCheck integerGrams directData pair0858 2175 = true :=
  row_decoded_column integerGrams directData pair0858 pair2175 2175 pair_query2175.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0858 pair2175 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0858 pair2175 14 25 53 55 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0858.permutations
    pair_query2175.permutations (row_hnum_of_cached_queries integerGrams directData pair0858 pair2175 858 2175 98 2 3 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0858
    pair_query2175 holo_map098 holo_dim2 holo_nums2 entry_holo2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 53 55 25 153 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0991 ordered_query3710 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    55 53 25 251 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0993 ordered_query3576 mixed_map251 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 53 55 14 251 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1728
    ordered_query3699 mixed_map251 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 55 53 14 153 2 6 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1730 ordered_query3565 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0181
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0858_2270 :
    rowColumnCheck integerGrams directData pair0858 2270 = true :=
  row_decoded_column integerGrams directData pair0858 pair2270 2270 pair_query2270.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0858 pair2270 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0858 pair2270 14 25 63 65 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0858.permutations
    pair_query2270.permutations (row_hnum_of_cached_queries integerGrams directData pair0858 pair2270 858 2270 98 2 3 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0858
    pair_query2270 holo_map098 holo_dim2 holo_nums2 entry_holo2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 63 65 25 152 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1001 ordered_query4380 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 14 65 63 25 250 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1003 ordered_query4246 mixed_map250 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 63 65 14 250 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query1738 ordered_query4369 mixed_map250 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25
    65 63 14 152 2 6 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1740 ordered_query4235 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0181 (by decide +kernel) )) scalar063_05)

theorem coefficient_0859_0095 :
    rowColumnCheck integerGrams directData pair0859 95 = true :=
  row_decoded_column integerGrams directData pair0859 pair0095 95 pair_query0095.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0859 pair0095 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0859 pair0095 14 26 1 29 0 0 0 0 0 pair_query0859.permutations pair_query0095.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0859 pair0095 859 95 106 3 3 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0859 pair_query0095 holo_map106 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 1 29
    26 192 2 18 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0939 ordered_query1969 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 29 1 26 170 2 4 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0967 ordered_query0093 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 1 29 14 170 2 19 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1743 ordered_query1957 mixed_map170 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 29 1 14 192 2 3 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1771 ordered_query0081 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0093 (by decide +kernel) )) scalar065_10)

theorem coefficient_0859_0348 :
    rowColumnCheck integerGrams directData pair0859 348 = true :=
  row_decoded_column integerGrams directData pair0859 pair0348 348 pair_query0348.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0859 pair0348 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0859
    pair0348 14 26 5 28 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0859.permutations pair_query0348.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0859 pair0348 859 348 106 3 3 6 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0859 pair_query0348 holo_map106
    holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 5 28 26 196 2 26 12 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0943 ordered_query1902 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 28 5 26 174 3 6 3 18 1
    (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0966 ordered_query0361 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0111
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 5 28 14 174 3 10 12 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1747 ordered_query1890
    mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 28 5 14 196 2 3 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1770 ordered_query0349 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0107 (by decide +kernel) )) scalar056_06)

theorem coefficient_0859_0585 :
    rowColumnCheck integerGrams directData pair0859 585 = true :=
  row_decoded_column integerGrams directData pair0859 pair0585 585 pair_query0585.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0859 pair0585 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0859 pair0585 14 26 9 27 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0859.permutations
    pair_query0585.permutations (row_hnum_of_cached_queries integerGrams directData pair0859 pair0585 859 585 106 3 3 5 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0859
    pair_query0585 holo_map106 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 9 27 26 132 2 26 12 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0947 ordered_query1835 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    27 9 26 238 3 6 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0965 ordered_query0629 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 9 27 14 238 3 10 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1751 ordered_query1823 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26
    27 9 14 132 2 3 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1769 ordered_query0617 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0107 (by decide +kernel) )) scalar056_02)

theorem coefficient_0859_0750 :
    rowColumnCheck integerGrams directData pair0859 750 = true :=
  row_decoded_column integerGrams directData pair0859 pair0750 750 pair_query0750.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0859 pair0750 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0859 pair0750 14 26 12 24 0 0 0 0 0 pair_query0859.permutations pair_query0750.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0859 pair0750 859 750 106 3 3 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0859 pair_query0750 holo_map106 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 12
    24 26 136 1 13 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0950 ordered_query1634 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0545 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 24 12 26 226 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0962 ordered_query0830 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 12 24 14 226 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1754 ordered_query1622 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 24 12 14 136 1 35 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1766 ordered_query0818
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1403 (by decide +kernel) )) scalar065_10)

theorem coefficient_0859_0803 :
    rowColumnCheck integerGrams directData pair0859 803 = true :=
  row_decoded_column integerGrams directData pair0859 pair0803 803 pair_query0803.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0859 pair0803 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0859 pair0803 14 26 13 23 0 0 0 0 0 pair_query0859.permutations pair_query0803.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0859 pair0803 859 803 106 3 3 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0859 pair_query0803 holo_map106 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 13
    23 26 128 1 23 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0951 ordered_query1567 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0925 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 23 13 26 234 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0961 ordered_query0897 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 13 23 14 234 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1755 ordered_query1555 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 23 13 14 128 1 15 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1765 ordered_query0885
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0633 (by decide +kernel) )) scalar065_10)

theorem coefficient_0859_0859 :
    rowColumnCheck integerGrams directData pair0859 859 = true :=
  row_decoded_column integerGrams directData pair0859 pair0859 859 pair_query0859.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0859 pair0859 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0859
    pair0859 14 26 14 26 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0859.permutations pair_query0859.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0859 pair0859 859 859 106 3 3 3 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0859 pair_query0859 holo_map106 holo_dim3
    holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 26 26 0 0 14 26 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0952
    ordered_query1768 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0964 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 26 14 26 106 3 3 3 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0964 ordered_query0964 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0057
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 14 26 14 106 3 10 10 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1756 ordered_query1756
    mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 26 14 14 0 0 26 14 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1768 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1756 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0859_0910 :
    rowColumnCheck integerGrams directData pair0859 910 = true :=
  row_decoded_column integerGrams directData pair0859 pair0910 910 pair_query0910.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0859 pair0910 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0859
    pair0910 14 26 15 25 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0859.permutations pair_query0910.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0859 pair0910 859 910 106 3 3 4 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0859 pair_query0910 holo_map106
    holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 15 25 26 8 1 23 25 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0953 ordered_query1701 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0945 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 25 15 26 98 2 3 4 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0963 ordered_query1031 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0088
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 15 25 14 98 2 13 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1757 ordered_query1689 mixed_map098
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 25 15 14 8 1 35 33 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1767 ordered_query1019 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1433 (by decide +kernel) )) scalar036_01)

theorem coefficient_0859_1022 :
    rowColumnCheck integerGrams directData pair0859 1022 = true :=
  row_decoded_column integerGrams directData pair0859 pair1022 1022 pair_query1022.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0859 pair1022 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0859
    pair1022 14 26 17 36 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0859.permutations pair_query1022.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0859 pair1022 859 1022 106 3 3 7 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0859 pair_query1022 holo_map106
    holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 17 36 26 194 3 3 17 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0955 ordered_query2438 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 36 17 26 168 2 4 26 28 1
    1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0974 ordered_query1165 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 17 36 14 168 2 23 13 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1759
    ordered_query2426 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 36 17 14 194 3 14 10
    18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1778 ordered_query1153 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0859_1252 :
    rowColumnCheck integerGrams directData pair0859 1252 = true :=
  row_decoded_column integerGrams directData pair0859 pair1252 1252 pair_query1252.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0859 pair1252 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0859 pair1252 14 26 22 31 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0859.permutations
    pair_query1252.permutations (row_hnum_of_cached_queries integerGrams directData pair0859 pair1252 859 1252 106 3 3 8 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0859
    pair_query1252 holo_map106 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 22 31 26 138 2 4 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0960 ordered_query2103 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    31 22 26 224 3 3 17 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0969 ordered_query1500 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 22 31 14 224 3 14 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1764 ordered_query2091 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26
    31 22 14 138 2 23 13 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1773 ordered_query1488 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0657 (by decide +kernel) )) scalar056_02)

theorem coefficient_0860_0159 :
    rowColumnCheck integerGrams directData pair0860 159 = true :=
  row_decoded_column integerGrams directData pair0860 pair0159 159 pair_query0159.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0860 pair0159 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0860 pair0159 14 27 2 28 0 0 0 0 0 pair_query0860.permutations pair_query0159.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0860 pair0159 860 159 238 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0860 pair_query0159 holo_map238 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 2
    28 27 64 1 12 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0940 ordered_query1903 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0505 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 28 2 27 174 3 6 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0966 ordered_query0161 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 2 28 14 174 3 11 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1811 ordered_query1890 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 28 2 14 64 1 35 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1837 ordered_query0148 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1402 (by decide +kernel) )) scalar065_10)

theorem coefficient_0860_0410 :
    rowColumnCheck integerGrams directData pair0860 410 = true :=
  row_decoded_column integerGrams directData pair0860 pair0410 410 pair_query0410.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0860 pair0410 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0860
    pair0410 14 27 6 29 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0860.permutations pair_query0410.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0860 pair0410 860 410 238 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0860 pair_query0410
    holo_map238 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 6 29 27 68 1 32 35 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0944 ordered_query1970 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    29 6 27 170 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0967 ordered_query0429 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 6 29 14 170 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1815
    ordered_query1957 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 29 6 14 68 1 25 22 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1838 ordered_query0416 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1022
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0860_0525 :
    rowColumnCheck integerGrams directData pair0860 525 = true :=
  row_decoded_column integerGrams directData pair0860 pair0525 525 pair_query0525.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0860 pair0525 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0860 pair0525 14 27 8 25 0 0 0 0 0 pair_query0860.permutations pair_query0525.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0860 pair0525 860 525 238 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0860 pair_query0525 holo_map238 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 8
    25 27 140 2 25 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0946 ordered_query1702 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0703 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 25 8 27 98 2 3 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0963 ordered_query0563 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 8 25 14 98 2 19 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1817 ordered_query1689 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 25 8 14 140 2 12 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1834 ordered_query0550 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0356 (by decide +kernel) )) scalar065_10)

theorem coefficient_0860_0584 :
    rowColumnCheck integerGrams directData pair0860 584 = true :=
  row_decoded_column integerGrams directData pair0860 pair0584 584 pair_query0584.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0860 pair0584 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0860 pair0584 14 27 9 26 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0860.permutations
    pair_query0584.permutations (row_hnum_of_cached_queries integerGrams directData pair0860 pair0584 860 584 238 3 6 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0860
    pair_query0584 holo_map238 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 9 26 27 132 2 26 3 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0947 ordered_query1769 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0731 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    26 9 27 106 3 3 5 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0964 ordered_query0630 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 9 26 14 106 3 13 10 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1818
    ordered_query1756 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 26 9 14 132 2 12 23 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1835 ordered_query0617 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0359
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0860_0638 :
    rowColumnCheck integerGrams directData pair0860 638 = true :=
  row_decoded_column integerGrams directData pair0860 pair0638 638 pair_query0638.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0860 pair0638 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0860 pair0638 14 27 10 23 0 0 0 0 0 pair_query0860.permutations pair_query0638.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0860 pair0638 860 638 238 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0860 pair_query0638 holo_map238 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    10 23 27 4 1 32 5 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0948 ordered_query1568 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1285 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 23 10 27 234 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0961 ordered_query0697 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 10 23 14 234 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1819 ordered_query1555 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 23 10 14 4 1 15 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1832 ordered_query0684 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0622 (by decide +kernel) )) scalar065_10)

theorem coefficient_0860_0695 :
    rowColumnCheck integerGrams directData pair0860 695 = true :=
  row_decoded_column integerGrams directData pair0860 pair0695 695 pair_query0695.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0860 pair0695 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0860
    pair0695 14 27 11 24 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0860.permutations pair_query0695.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0860 pair0695 860 695 238 3 6 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0860 pair_query0695
    holo_map238 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 11 24 27 12 2 26 3 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0949 ordered_query1635 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0731 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 24 11 27 226 3 3 5 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0962 ordered_query0764 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0059
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 11 24 14 226 3 13 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1820 ordered_query1622
    mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 24 11 14 12 2 12 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1833 ordered_query0751 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0359 (by decide +kernel) )) scalar056_06)

theorem coefficient_0860_0860 :
    rowColumnCheck integerGrams directData pair0860 860 = true :=
  row_decoded_column integerGrams directData pair0860 pair0860 860 pair_query0860.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0860 pair0860 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0860
    pair0860 14 27 14 27 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0860.permutations pair_query0860.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0860 pair0860 860 860 238 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0860 pair_query0860 holo_map238
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 27 27 0 0 14 27 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0952 ordered_query1836 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0965 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 27
    14 27 238 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0965 ordered_query0965 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 14 27 14 238 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1823
    ordered_query1823 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 27 14 14 0 0 27 14 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1836 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1823 (by decide +kernel) )) scalar056_13)

theorem coefficient_0860_1070 :
    rowColumnCheck integerGrams directData pair0860 1070 = true :=
  row_decoded_column integerGrams directData pair0860 pair1070 1070 pair_query1070.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0860 pair1070 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0860 pair1070 14 27 18 35 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0860.permutations
    pair_query1070.permutations (row_hnum_of_cached_queries integerGrams directData pair0860 pair1070 860 1070 238 3 6 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0860
    pair_query1070 holo_map238 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 18 35 27 66 2 3 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0956 ordered_query2372 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    35 18 27 172 3 6 16 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0973 ordered_query1233 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 18 35 14 172 3 15 12 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1827
    ordered_query2359 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 35 18 14 66 2 23 12 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1844 ordered_query1220 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0656
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0860_1208 :
    rowColumnCheck integerGrams directData pair0860 1208 = true :=
  row_decoded_column integerGrams directData pair0860 pair1208 1208 pair_query1208.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0860 pair1208 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0860
    pair1208 14 27 21 32 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0860.permutations pair_query1208.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0860 pair1208 860 1208 238 3 6 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0860 pair_query1208
    holo_map238 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 21 32 27 142 3 6 16 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0959 ordered_query2171 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    32 21 27 96 2 3 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0970 ordered_query1434 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 21 32 14 96 2 23 12 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1830 ordered_query2158 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0656 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 27 32 21 14 142 3 15 12 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1841 ordered_query1421 mixed_map142 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) )) scalar056_05)

theorem coefficient_0861_0158 :
    rowColumnCheck integerGrams directData pair0861 158 = true :=
  row_decoded_column integerGrams directData pair0861 pair0158 158 pair_query0158.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0861 pair0158 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0861 pair0158 14 28 2 27 0 0 0 0 0 pair_query0861.permutations pair_query0158.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0861 pair0158 861 158 174 3 6 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0861 pair_query0158 holo_map174 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 2 27
    28 64 1 12 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0940 ordered_query1837 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0515 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 27 2 28 238 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0965 ordered_query0162 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 2 27 14 238 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1878 ordered_query1823 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 27 2 14 64 1 25 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1903 ordered_query0148 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1002 (by decide +kernel) )) scalar065_10)

theorem coefficient_0861_0283 :
    rowColumnCheck integerGrams directData pair0861 283 = true :=
  row_decoded_column integerGrams directData pair0861 pair0283 283 pair_query0283.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0861 pair0283 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0861 pair0283 14 28 4 25 0 0 0 0 0 pair_query0861.permutations pair_query0283.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0861 pair0283 861 283 174 3 6 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0861 pair_query0283 holo_map174 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 4 25
    28 204 2 25 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0942 ordered_query1703 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0703 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 25 4 28 98 2 3 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0963 ordered_query0296 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 4 25 14 98 2 18 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1880 ordered_query1689 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 25 4 14 204 2 12 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1901 ordered_query0282
    mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0356 (by decide +kernel) )) scalar065_10)

theorem coefficient_0861_0346 :
    rowColumnCheck integerGrams directData pair0861 346 = true :=
  row_decoded_column integerGrams directData pair0861 pair0346 346 pair_query0346.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0861 pair0346 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0861
    pair0346 14 28 5 26 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0861.permutations pair_query0346.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0861 pair0346 861 346 174 3 6 3 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0861 pair_query0346 holo_map174
    holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 5 26 28 196 2 26 3 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0943 ordered_query1770 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0731 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 26 5 28 106 3 3 6 18 1
    (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0964 ordered_query0363 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0060
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 5 26 14 106 3 12 10 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1881 ordered_query1756
    mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 26 5 14 196 2 12 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1902 ordered_query0349 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0359 (by decide +kernel) )) scalar056_06)

theorem coefficient_0861_0404 :
    rowColumnCheck integerGrams directData pair0861 404 = true :=
  row_decoded_column integerGrams directData pair0861 pair0404 404 pair_query0404.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0861 pair0404 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0861 pair0404 14 28 6 23 0 0 0 0 0 pair_query0861.permutations pair_query0404.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0861 pair0404 861 404 174 3 6 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0861 pair_query0404 holo_map174 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 6 23
    28 68 1 32 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0944 ordered_query1569 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1285 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 14 23 6 28 234 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0961 ordered_query0430 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0042
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 6 23 14 234 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1882 ordered_query1555 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 23 6 14 68 1 15 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1899 ordered_query0416 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0622 (by decide +kernel) )) scalar065_10)

theorem coefficient_0861_0465 :
    rowColumnCheck integerGrams directData pair0861 465 = true :=
  row_decoded_column integerGrams directData pair0861 pair0465 465 pair_query0465.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0861 pair0465 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0861 pair0465 14 28 7 24 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0861.permutations
    pair_query0465.permutations (row_hnum_of_cached_queries integerGrams directData pair0861 pair0465 861 465 174 3 6 4 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0861
    pair_query0465 holo_map174 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 7 24 28 76 2 26 3 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0945 ordered_query1636 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0731 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    24 7 28 226 3 3 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0962 ordered_query0497 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 7 24 14 226 3 12 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1883 ordered_query1622 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    24 7 14 76 2 12 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1900 ordered_query0483 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0359 (by decide +kernel) )) scalar056_02)

theorem coefficient_0861_0644 :
    rowColumnCheck integerGrams directData pair0861 644 = true :=
  row_decoded_column integerGrams directData pair0861 pair0644 644 pair_query0644.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0861 pair0644 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0861
    pair0644 14 28 10 29 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0861.permutations pair_query0644.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0861 pair0644 861 644 174 3 6 5 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0861 pair_query0644 holo_map174
    holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 10 29 28 4 1 32 35 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0948 ordered_query1971 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 29 10 28 170 2 4 3 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0967 ordered_query0698 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0115
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 10 29 14 170 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1886 ordered_query1957
    mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 29 10 14 4 1 25 22 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1905 ordered_query0684 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1022 (by decide +kernel) )) scalar036_01)

theorem coefficient_0861_0861 :
    rowColumnCheck integerGrams directData pair0861 861 = true :=
  row_decoded_column integerGrams directData pair0861 pair0861 861 pair_query0861.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0861 pair0861 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0861
    pair0861 14 28 14 28 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0861.permutations pair_query0861.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0861 pair0861 861 861 174 3 6 6 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0861 pair_query0861 holo_map174 holo_dim3
    holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 28 28 0 0 14 28 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0952
    ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0966 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 28 14 28 174 3 6 6 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0966 ordered_query0966 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0114
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 14 28 14 174 3 12 12 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1890 ordered_query1890
    mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 14 14 0 0 28 14 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1904 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1890 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0861_1069 :
    rowColumnCheck integerGrams directData pair0861 1069 = true :=
  row_decoded_column integerGrams directData pair0861 pair1069 1069 pair_query1069.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0861 pair1069 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0861
    pair1069 14 28 18 34 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0861.permutations pair_query1069.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0861 pair1069 861 1069 174 3 6 7 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0861 pair_query1069 holo_map174
    holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 18 34 28 66 2 3 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0956 ordered_query2306 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 34 18 28 236 3 6 16 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0972 ordered_query1234 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 18 34 14 236 3 15 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1894 ordered_query2292
    mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 34 18 14 66 2 22 12 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1910 ordered_query1220 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0628 (by decide +kernel) )) scalar056_06)

theorem coefficient_0861_1162 :
    rowColumnCheck integerGrams directData pair0861 1162 = true :=
  row_decoded_column integerGrams directData pair0861 pair1162 1162 pair_query1162.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0861 pair1162 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0861 pair1162 14 28 20 32 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0861.permutations
    pair_query1162.permutations (row_hnum_of_cached_queries integerGrams directData pair0861 pair1162 861 1162 174 3 6 8 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0861
    pair_query1162 holo_map174 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 20 32 28 206 3 6 16 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0958 ordered_query2172 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    32 20 28 96 2 3 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0970 ordered_query1368 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 20 32 14 96 2 22 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1896 ordered_query2158 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0628 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 28 32 20 14 206 3 15 12 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1908 ordered_query1354 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) )) scalar056_01)

theorem coefficient_0862_0025 :
    rowColumnCheck integerGrams directData pair0862 25 = true :=
  row_decoded_column integerGrams directData pair0862 pair0025 25 pair_query0025.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0862 pair0025 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0862 pair0025 14 29 0 25 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0862.permutations
    pair_query0025.permutations (row_hnum_of_cached_queries integerGrams directData pair0862 pair0025 862 25 170 2 4 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0862
    pair_query0025 holo_map170 holo_dim2 holo_nums2 entry_holo2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 0 25 29 200 2 17 3 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0938 ordered_query1704 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0479 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    25 0 29 98 2 3 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0963 ordered_query0029 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 0 25 14 98 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query1943
    ordered_query1689 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 25 0 14 200 2 12 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1968 ordered_query0014 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0336
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0862_0092 :
    rowColumnCheck integerGrams directData pair0862 92 = true :=
  row_decoded_column integerGrams directData pair0862 pair0092 92 pair_query0092.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0862 pair0092 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0862 pair0092 14 29 1 26 0 0 0 0 0 pair_query0862.permutations pair_query0092.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0862 pair0092 862 92 170 2 4 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0862 pair_query0092 holo_map170 holo_dim2 holo_nums2 entry_holo2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 1
    26 29 192 2 18 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0939 ordered_query1771 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0507 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 26 1 29 106 3 3 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0964 ordered_query0096 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 1 26 14 106 3 11 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1944 ordered_query1756 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 26 1 14 192 2 12 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1969 ordered_query0081 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0345 (by decide +kernel) )) scalar065_10)

theorem coefficient_0862_0154 :
    rowColumnCheck integerGrams directData pair0862 154 = true :=
  row_decoded_column integerGrams directData pair0862 pair0154 154 pair_query0154.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0862 pair0154 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0862 pair0154 14 29 2 23 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0862.permutations
    pair_query0154.permutations (row_hnum_of_cached_queries integerGrams directData pair0862 pair0154 862 154 170 2 4 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0862
    pair_query0154 holo_map170 holo_dim2 holo_nums2 entry_holo2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 2 23 29 64 1 12 5 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0940 ordered_query1570 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0485 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    23 2 29 234 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0961 ordered_query0163 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 2 23 14 234 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1945
    ordered_query1555 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 23 2 14 64 1 15 2 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1966 ordered_query0148 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0602
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0862_0219 :
    rowColumnCheck integerGrams directData pair0862 219 = true :=
  row_decoded_column integerGrams directData pair0862 pair0219 219 pair_query0219.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0862 pair0219 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0862 pair0219 14 29 3 24 0 0 0 0 0 pair_query0862.permutations pair_query0219.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0862 pair0219 862 219 170 2 4 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0862 pair_query0219 holo_map170 holo_dim2 holo_nums2 entry_holo2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    3 24 29 72 2 18 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0941 ordered_query1637 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0507 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 24 3 29 226 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0962 ordered_query0230 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 3 24 14 226 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1946 ordered_query1622 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 24 3 14 72 2 12 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1967 ordered_query0215 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0345 (by decide +kernel) )) scalar065_10)

theorem coefficient_0862_0408 :
    rowColumnCheck integerGrams directData pair0862 408 = true :=
  row_decoded_column integerGrams directData pair0862 pair0408 408 pair_query0408.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0862 pair0408 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0862 pair0408 14 29 6 27 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0862.permutations
    pair_query0408.permutations (row_hnum_of_cached_queries integerGrams directData pair0862 pair0408 862 408 170 2 4 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0862
    pair_query0408 holo_map170 holo_dim2 holo_nums2 entry_holo2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 6 27 29 68 1 32 25 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0944 ordered_query1838 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1305 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 27 6 29 238 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0965 ordered_query0431 mixed_map238
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 6 27 14 238 3 13 12 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1949 ordered_query1823 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 27 6 14 68 1 35 22 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1970 ordered_query0416 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1422 (by decide +kernel) )) scalar063_00)

theorem coefficient_0862_0643 :
    rowColumnCheck integerGrams directData pair0862 643 = true :=
  row_decoded_column integerGrams directData pair0862 pair0643 643 pair_query0643.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0862 pair0643 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0862 pair0643 14 29 10 28 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0862.permutations
    pair_query0643.permutations (row_hnum_of_cached_queries integerGrams directData pair0862 pair0643 862 643 170 2 4 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0862
    pair_query0643 holo_map170 holo_dim2 holo_nums2 entry_holo2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 10 28 29 4 1 32 25 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0948 ordered_query1905 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    28 10 29 174 3 6 5 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0966 ordered_query0699 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 10 28 14 174 3 13 12 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1953
    ordered_query1890 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 28 10 14 4 1 35 22 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1971 ordered_query0684 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1422
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0862_0862 :
    rowColumnCheck integerGrams directData pair0862 862 = true :=
  row_decoded_column integerGrams directData pair0862 pair0862 862 pair_query0862.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0862 pair0862 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0862
    pair0862 14 29 14 29 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0862.permutations pair_query0862.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0862 pair0862 862 862 170 2 4 4 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0862 pair_query0862 holo_map170
    holo_dim2 holo_nums2 entry_holo2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 29 29 0 0 14 29 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query0952 ordered_query1972 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0967 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 29
    14 29 170 2 4 4 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0967 ordered_query0967 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 14 29 14 170 2 13 13 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1957
    ordered_query1957 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0377 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 29 14 14 0 0 29 14 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1972 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1957 (by decide +kernel) )) scalar063_06)

theorem coefficient_0862_0968 :
    rowColumnCheck integerGrams directData pair0862 968 = true :=
  row_decoded_column integerGrams directData pair0862 pair0968 968 pair_query0968.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0862 pair0968 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0862 pair0968 14 29 16 32 0 0 0 0 0 pair_query0862.permutations pair_query0968.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0862 pair0968 862 968 170 2 4 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0862 pair_query0968 holo_map170 holo_dim2 holo_nums2 entry_holo2_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    16 32 29 202 3 2 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0954 ordered_query2173 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 32 16 29 96 2 3 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0970 ordered_query1101 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 16 32 14 96 2 21 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1959 ordered_query2158
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 32 16 14 202 3 15 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1975 ordered_query1086 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
