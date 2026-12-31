/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First006/Proofs/ColumnBatches/Batch008
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First006/Proofs/ColumnBatches/Batch008.coefficient_0432_1672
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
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

theorem coefficient_0432_1672 :
    rowColumnCheck integerGrams directData pair0432 1672 = true :=
  row_decoded_column integerGrams directData pair0432 pair1672 1672 pair_query1672.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0432 pair1672 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0432 pair1672 6 51 32 56 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0432.permutations
    pair_query1672.permutations (row_hnum_of_cached_queries integerGrams directData pair0432 pair1672 432 1672 153 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0432
    pair_query1672 holo_map153 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 32 56 51 36 2 3 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0434 ordered_query3803 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0099 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 56 32 51 189 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0458 ordered_query2195 mixed_map189 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 32 56 6 189 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3449 ordered_query3758 mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    56 32 6 36 2 6 12 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3473 ordered_query2150 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0180 (by decide +kernel) )) scalar063_05)

theorem coefficient_0432_1835 :
    rowColumnCheck integerGrams directData pair0432 1835 = true :=
  row_decoded_column integerGrams directData pair0432 pair1835 1835 pair_query1835.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0432 pair1835 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0432 pair1835 6 51 37 59 0 0 0 0 0 pair_query0432.permutations pair_query1835.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0432 pair1835 432 1835 153 2 2 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0432 pair_query1835 holo_map153 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    37 59 51 141 3 2 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0439 ordered_query4004 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 59 37 51 20 2 3 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0461 ordered_query2530 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 37 59 6 20 2 21 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3454 ordered_query3959
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 59 37 6 141 3 15 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3476 ordered_query2485 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_0432_1865 :
    rowColumnCheck integerGrams directData pair0432 1865 = true :=
  row_decoded_column integerGrams directData pair0432 pair1865 1865 pair_query1865.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0432 pair1865 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0432 pair1865 6 51 38 60 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0432.permutations
    pair_query1865.permutations (row_hnum_of_cached_queries integerGrams directData pair0432 pair1865 432 1865 153 2 2 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0432
    pair_query1865 holo_map153 holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 38 60 51 133 3 3 16 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0440 ordered_query4071 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    60 38 51 28 3 3 16 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0462 ordered_query2597 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 38 60 6 28 3 15 10 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3455
    ordered_query4026 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 60 38 6 133 3 15 10 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3477 ordered_query2552 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280
    (by decide +kernel) )) scalar063_02)

theorem coefficient_0432_1890 :
    rowColumnCheck integerGrams directData pair0432 1890 = true :=
  row_decoded_column integerGrams directData pair0432 pair1890 1890 pair_query1890.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0432 pair1890 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0432 pair1890 6 51 39 57 0 0 0 0 0 pair_query0432.permutations pair_query1890.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0432 pair1890 432 1890 153 2 2 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0432 pair_query1890 holo_map153 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    39 57 51 5 2 3 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0441 ordered_query3870 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 57 39 51 156 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0459 ordered_query2664 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 39 57 6 156 3 15 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3456 ordered_query3825 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 57 39 6 5 2 21 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3474 ordered_query2619 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) )) scalar065_10)

theorem coefficient_0432_1918 :
    rowColumnCheck integerGrams directData pair0432 1918 = true :=
  row_decoded_column integerGrams directData pair0432 pair1918 1918 pair_query1918.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0432 pair1918 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0432
    pair1918 6 51 40 58 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0432.permutations pair_query1918.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0432 pair1918 432 1918 153 2 2 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0432 pair_query1918 holo_map153
    holo_dim2 holo_nums2 entry_holo2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 40 58 51 13 3 3 16 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0442 ordered_query3937 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 58 40 51 148 3 3 16 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0460 ordered_query2731 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 40 58 6 148 3 15 10 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3457 ordered_query3892
    mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 58 40 6 13 3 15 10 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3475 ordered_query2686 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280 (by decide +kernel) )) scalar063_01)

theorem coefficient_0433_0184 :
    rowColumnCheck integerGrams directData pair0433 184 = true :=
  row_decoded_column integerGrams directData pair0433 pair0184 184 pair_query0184.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0433 pair0184 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0433 pair0184 6 52 2 53 0 0 0 0 0 pair_query0433.permutations pair_query0184.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0433 pair0184 433 184 217 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0433 pair_query0184 holo_map217 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 2
    53 52 4 1 12 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0404 ordered_query3603 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0518 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 53 2 52 221 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0455 ordered_query0186 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0090
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 2 53 6 221 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3486 ordered_query3557 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 53 2 6 4 1 28 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3537 ordered_query0140 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1122 (by decide +kernel) )) scalar065_10)

theorem coefficient_0433_0433 :
    rowColumnCheck integerGrams directData pair0433 433 = true :=
  row_decoded_column integerGrams directData pair0433 pair0433 433 pair_query0433.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0433 pair0433 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0433
    pair0433 6 52 6 52 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0433.permutations pair_query0433.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0433 pair0433 433 433 217 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0433 pair_query0433 holo_map217
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 52 52 0 0 6 52 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0408 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0454 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 52 6
    52 217 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0454 ordered_query0454 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 6 52 6 217 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3490
    ordered_query3490 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 52 6 6 0 0 52 6 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3536 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3490 (by decide +kernel) )) scalar056_13)

theorem coefficient_0433_0666 :
    rowColumnCheck integerGrams directData pair0433 666 = true :=
  row_decoded_column integerGrams directData pair0433 pair0666 666 pair_query0666.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0433 pair0666 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0433
    pair0666 6 52 10 51 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0433.permutations pair_query0666.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0433 pair0666 433 666 217 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0433 pair_query0666
    holo_map217 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 10 51 52 64 1 32 38 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0412 ordered_query3469 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    51 10 52 153 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0453 ordered_query0722 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 10 51 6 153 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3494
    ordered_query3423 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 51 10 6 64 1 28 22 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3535 ordered_query0676 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1142
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0433_0775 :
    rowColumnCheck integerGrams directData pair0433 775 = true :=
  row_decoded_column integerGrams directData pair0433 pair0775 775 pair_query0775.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0433 pair0775 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0433 pair0775 6 52 12 49 0 0 0 0 0 pair_query0433.permutations pair_query0775.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0433 pair0775 433 775 217 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0433 pair_query0775 holo_map217 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 12
    49 52 204 2 21 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0414 ordered_query3335 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0594 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 49 12 52 21 2 3 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0451 ordered_query0856 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 12 49 6 21 2 18 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3496 ordered_query3289 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 49 12 6 204 2 15 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3533 ordered_query0810
    mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0444 (by decide +kernel) )) scalar065_10)

theorem coefficient_0433_0830 :
    rowColumnCheck integerGrams directData pair0433 830 = true :=
  row_decoded_column integerGrams directData pair0433 pair0830 830 pair_query0830.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0433 pair0830 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0433 pair0830 6 52 13 50 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0433.permutations
    pair_query0830.permutations (row_hnum_of_cached_queries integerGrams directData pair0433 pair0830 433 830 217 3 6 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0433
    pair_query0830 holo_map217 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 13 50 52 196 2 22 6 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0415 ordered_query3402 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0622 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    50 13 52 29 3 3 6 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0452 ordered_query0923 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 13 50 6 29 3 12 10 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3497
    ordered_query3356 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 50 13 6 196 2 15 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3534 ordered_query0877 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0447
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0433_0880 :
    rowColumnCheck integerGrams directData pair0433 880 = true :=
  row_decoded_column integerGrams directData pair0433 pair0880 880 pair_query0880.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0433 pair0880 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0433 pair0880 6 52 14 47 0 0 0 0 0 pair_query0433.permutations pair_query0880.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0433 pair0880 433 880 217 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0433 pair_query0880 holo_map217 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 14
    47 52 68 1 22 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0416 ordered_query3201 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0888 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 47 14 52 157 3 2 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0449 ordered_query0990 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 14 47 6 157 3 12 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3498 ordered_query3155 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 47 14 6 68 1 18 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3531 ordered_query0944 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0752 (by decide +kernel) )) scalar065_10)

theorem coefficient_0433_0933 :
    rowColumnCheck integerGrams directData pair0433 933 = true :=
  row_decoded_column integerGrams directData pair0433 pair0933 933 pair_query0933.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0433 pair0933 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0433
    pair0933 6 52 15 48 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0433.permutations pair_query0933.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0433 pair0933 433 933 217 3 6 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0433 pair_query0933
    holo_map217 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 15 48 52 76 2 22 6 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0417 ordered_query3268 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0622 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    48 15 52 149 3 3 6 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0450 ordered_query1057 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 15 48 6 149 3 12 10 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3499
    ordered_query3222 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 48 15 6 76 2 15 27 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3532 ordered_query1011 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0447
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0433_1896 :
    rowColumnCheck integerGrams directData pair0433 1896 = true :=
  row_decoded_column integerGrams directData pair0433 pair1896 1896 pair_query1896.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0433 pair1896 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0433 pair1896 6 52 39 63 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0433.permutations
    pair_query1896.permutations (row_hnum_of_cached_queries integerGrams directData pair0433 pair1896 433 1896 217 3 6 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0433
    pair_query1896 holo_map217 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 39 63 52 5 2 3 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0441 ordered_query4273 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    63 39 52 220 3 5 16 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0465 ordered_query2665 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 39 63 6 220 3 15 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3523 ordered_query4227 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    63 39 6 5 2 22 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3547 ordered_query2619 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0628 (by decide +kernel) )) scalar056_02)

theorem coefficient_0433_1994 :
    rowColumnCheck integerGrams directData pair0433 1994 = true :=
  row_decoded_column integerGrams directData pair0433 pair1994 1994 pair_query1994.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0433 pair1994 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0433
    pair1994 6 52 43 59 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0433.permutations pair_query1994.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0433 pair1994 433 1994 217 3 6 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0433 pair_query1994
    holo_map217 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 43 59 52 205 3 5 16 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0445 ordered_query4005 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    59 43 52 20 2 3 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0461 ordered_query2933 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 43 59 6 20 2 22 12 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query3527 ordered_query3959 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0628 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 59 43 6 205 3 15 13 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3543 ordered_query2887 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) )) scalar056_05)

theorem coefficient_0434_0183 :
    rowColumnCheck integerGrams directData pair0434 183 = true :=
  row_decoded_column integerGrams directData pair0434 pair0183 183 pair_query0183.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0434 pair0183 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0434 pair0183 6 53 2 52 0 0 0 0 0 pair_query0434.permutations pair_query0183.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0434 pair0183 434 183 221 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0434 pair_query0183 holo_map221 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 2
    52 53 4 1 12 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0404 ordered_query3537 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0508 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 52 2 53 217 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0454 ordered_query0187 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0108
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 2 52 6 217 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3553 ordered_query3490 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 52 2 6 4 1 38 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3603 ordered_query0140 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1522 (by decide +kernel) )) scalar065_10)

theorem coefficient_0434_0434 :
    rowColumnCheck integerGrams directData pair0434 434 = true :=
  row_decoded_column integerGrams directData pair0434 pair0434 434 pair_query0434.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0434 pair0434 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0434
    pair0434 6 53 6 53 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0434.permutations pair_query0434.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0434 pair0434 434 434 221 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0434 pair_query0434 holo_map221
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 53 53 0 0 6 53 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0408 ordered_query3604 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0455 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 53 6
    53 221 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0455 ordered_query0455 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 6 53 6 221 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3557
    ordered_query3557 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 53 6 6 0 0 53 6 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3604 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3557 (by decide +kernel) )) scalar056_13)

theorem coefficient_0434_0549 :
    rowColumnCheck integerGrams directData pair0434 549 = true :=
  row_decoded_column integerGrams directData pair0434 pair0549 549 pair_query0549.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0434 pair0549 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0434 pair0549 6 53 8 49 0 0 0 0 0 pair_query0434.permutations pair_query0549.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0434 pair0549 434 549 221 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0434 pair_query0549 holo_map221 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 8
    49 53 200 2 25 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0410 ordered_query3336 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0706 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 49 8 53 21 2 3 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0451 ordered_query0589 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 8 49 6 21 2 19 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3559 ordered_query3289 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 49 8 6 200 2 15 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3600 ordered_query0542 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0440 (by decide +kernel) )) scalar065_10)

theorem coefficient_0434_0608 :
    rowColumnCheck integerGrams directData pair0434 608 = true :=
  row_decoded_column integerGrams directData pair0434 pair0608 608 pair_query0608.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0434 pair0608 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0434
    pair0608 6 53 9 50 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0434.permutations pair_query0608.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0434 pair0608 434 608 221 3 5 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0434 pair_query0608
    holo_map221 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 9 50 53 192 2 26 6 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0411 ordered_query3403 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0734 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 50 9 53 29 3 3 5 18 1 1
    23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0452 ordered_query0656 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0059
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 9 50 6 29 3 13 10 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3560 ordered_query3356 mixed_map029
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 50 9 6 192 2 15 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3601 ordered_query0609 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0443 (by decide +kernel) )) scalar056_06)

theorem coefficient_0434_0662 :
    rowColumnCheck integerGrams directData pair0434 662 = true :=
  row_decoded_column integerGrams directData pair0434 pair0662 662 pair_query0662.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0434 pair0662 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0434 pair0662 6 53 10 47 0 0 0 0 0 pair_query0434.permutations pair_query0662.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0434 pair0662 434 662 221 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0434 pair_query0662 holo_map221 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 10
    47 53 64 1 32 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0412 ordered_query3202 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1288 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 47 10 53 157 3 2 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0449 ordered_query0723 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 10 47 6 157 3 13 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3561 ordered_query3155 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 47 10 6 64 1 18 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3598 ordered_query0676 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0742 (by decide +kernel) )) scalar065_10)

theorem coefficient_0434_0719 :
    rowColumnCheck integerGrams directData pair0434 719 = true :=
  row_decoded_column integerGrams directData pair0434 pair0719 719 pair_query0719.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0434 pair0719 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0434 pair0719 6 53 11 48 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0434.permutations
    pair_query0719.permutations (row_hnum_of_cached_queries integerGrams directData pair0434 pair0719 434 719 221 3 5 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0434
    pair_query0719 holo_map221 holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 11 48 53 72 2 26 6 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0413 ordered_query3269 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0734 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    48 11 53 149 3 3 5 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0450 ordered_query0790 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 11 48 6 149 3 13 10 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3562
    ordered_query3222 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 48 11 6 72 2 15 23 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3599 ordered_query0743 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0443
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0434_0884 :
    rowColumnCheck integerGrams directData pair0434 884 = true :=
  row_decoded_column integerGrams directData pair0434 pair0884 884 pair_query0884.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0434 pair0884 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0434
    pair0884 6 53 14 51 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0434.permutations pair_query0884.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0434 pair0884 434 884 221 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0434 pair_query0884
    holo_map221 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 14 51 53 68 1 22 28 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0416 ordered_query3470 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0908 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    51 14 53 153 2 2 4 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0453 ordered_query0991 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 14 51 6 153 2 13 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3565
    ordered_query3423 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0375 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 51 14 6 68 1 38 32 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3602 ordered_query0944 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1552
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0434_1895 :
    rowColumnCheck integerGrams directData pair0434 1895 = true :=
  row_decoded_column integerGrams directData pair0434 pair1895 1895 pair_query1895.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0434 pair1895 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0434
    pair1895 6 53 39 62 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0434.permutations pair_query1895.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0434 pair1895 434 1895 221 3 5 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0434 pair_query1895
    holo_map221 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 39 62 53 5 2 3 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0441 ordered_query4207 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 62 39 53 216 3 6 16 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0464 ordered_query2666 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 39 62 6 216 3 15 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3590 ordered_query4160
    mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 62 39 6 5 2 23 12 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3613 ordered_query2619 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0656 (by decide +kernel) )) scalar056_06)

theorem coefficient_0434_1970 :
    rowColumnCheck integerGrams directData pair0434 1970 = true :=
  row_decoded_column integerGrams directData pair0434 pair1970 1970 pair_query1970.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0434 pair1970 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0434 pair1970 6 53 42 59 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0434.permutations
    pair_query1970.permutations (row_hnum_of_cached_queries integerGrams directData pair0434 pair1970 434 1970 221 3 5 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0434
    pair_query1970 holo_map221 holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 42 59 53 201 3 6 16 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0444 ordered_query4006 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    59 42 53 20 2 3 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0461 ordered_query2867 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 42 59 6 20 2 23 12 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3593 ordered_query3959 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0656 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 53 59 42 6 201 3 15 12 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3610 ordered_query2820 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) )) scalar056_01)

theorem coefficient_0435_0435 :
    rowColumnCheck integerGrams directData pair0435 435 = true :=
  row_decoded_column integerGrams directData pair0435 pair0435 435 pair_query0435.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0435 pair0435 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0435
    pair0435 6 54 6 54 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0435.permutations pair_query0435.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0435 pair0435 435 435 159 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0435 pair_query0435 holo_map159 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 54 54 0 0 6 54 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0408
    ordered_query3672 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0456 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 54 6 54 159 4 0 0 6 1
    1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0456 ordered_query0456 mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 6 54 6 159 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3624 ordered_query3624 mixed_map159
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 54 6 6 0 0 54 6 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3672 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3624 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0435_1086 :
    rowColumnCheck integerGrams directData pair0435 1086 = true :=
  row_decoded_column integerGrams directData pair0435 pair1086 1086 pair_query1086.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0435 pair1086 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0435
    pair1086 6 54 18 51 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0435.permutations pair_query1086.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0435 pair1086 435 1086 159 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0435 pair_query1086 holo_map159
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 18 51 54 6 2 3 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0420 ordered_query3471 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 51 18 54 153 2 2 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0453 ordered_query1260 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0061
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 18 51 6 153 2 14 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3636 ordered_query3423 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0403 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 51 18 6 6 2 15 12 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3669 ordered_query1212 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0432 (by decide +kernel) )) scalar036_00)

theorem coefficient_0435_1179 :
    rowColumnCheck integerGrams directData pair0435 1179 = true :=
  row_decoded_column integerGrams directData pair0435 pair1179 1179 pair_query1179.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0435 pair1179 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0435
    pair1179 6 54 20 49 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0435.permutations pair_query1179.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0435 pair1179 435 1179 159 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0435 pair_query1179 holo_map159
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 20 49 54 138 2 2 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0422 ordered_query3337 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 49 20 54 21 2 3 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0451 ordered_query1394 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0089
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 20 49 6 21 2 14 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3638 ordered_query3289 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0404 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 49 20 6 138 2 15 11 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3667 ordered_query1346 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0431 (by decide +kernel) )) scalar036_00)

theorem coefficient_0436_0436 :
    rowColumnCheck integerGrams directData pair0436 436 = true :=
  row_decoded_column integerGrams directData pair0436 pair0436 436 pair_query0436.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0436 pair0436 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0436
    pair0436 6 55 6 55 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0436.permutations pair_query0436.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0436 pair0436 436 436 191 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0436 pair_query0436 holo_map191 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 55 55 0 0 6 55 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0408
    ordered_query3740 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0457 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 55 6 55 191 4 0 0 6 1
    1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0457 ordered_query0457 mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 6 55 6 191 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3691 ordered_query3691 mixed_map191
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 55 6 6 0 0 55 6 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3740 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3691 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0436_1401 :
    rowColumnCheck integerGrams directData pair0436 1401 = true :=
  row_decoded_column integerGrams directData pair0436 pair1401 1401 pair_query1401.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0436 pair1401 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0436
    pair1401 6 55 25 51 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0436.permutations pair_query1401.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0436 pair1401 436 1401 191 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0436 pair_query1401 holo_map191
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 25 51 55 38 2 3 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0427 ordered_query3472 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 51 25 55 153 2 2 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0453 ordered_query1730 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0062
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 25 51 6 153 2 15 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3710 ordered_query3423 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0431 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 51 25 6 38 2 15 12 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3736 ordered_query1681 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0432 (by decide +kernel) )) scalar036_00)

theorem coefficient_0436_1480 :
    rowColumnCheck integerGrams directData pair0436 1480 = true :=
  row_decoded_column integerGrams directData pair0436 pair1480 1480 pair_query1480.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0436 pair1480 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0436
    pair1480 6 55 27 49 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0436.permutations pair_query1480.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0436 pair1480 436 1480 191 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0436 pair_query1480 holo_map191
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 27 49 55 170 2 2 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0429 ordered_query3338 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 49 27 55 21 2 3 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0451 ordered_query1864 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0090
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 27 49 6 21 2 15 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3712 ordered_query3289 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0432 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 49 27 6 170 2 15 11 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3734 ordered_query1815 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0431 (by decide +kernel) )) scalar036_00)

theorem coefficient_0437_0437 :
    rowColumnCheck integerGrams directData pair0437 437 = true :=
  row_decoded_column integerGrams directData pair0437 pair0437 437 pair_query0437.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0437 pair0437 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0437
    pair0437 6 56 6 56 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0437.permutations pair_query0437.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0437 pair0437 437 437 189 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0437 pair_query0437 holo_map189 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 56 56 0 0 6 56 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0408
    ordered_query3808 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0458 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 56 6 56 189 4 0 0 6 1
    1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0458 ordered_query0458 mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 6 56 6 189 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3758 ordered_query3758 mixed_map189
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 56 6 6 0 0 56 6 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3808 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3758 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0437_1667 :
    rowColumnCheck integerGrams directData pair0437 1667 = true :=
  row_decoded_column integerGrams directData pair0437 pair1667 1667 pair_query1667.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0437 pair1667 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0437
    pair1667 6 56 32 51 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0437.permutations pair_query1667.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0437 pair1667 437 1667 189 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0437 pair_query1667 holo_map189
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 32 51 56 36 2 3 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0434 ordered_query3473 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 51
    32 56 153 2 2 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0453 ordered_query2200 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 32 51 6 153 2 16 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3784
    ordered_query3423 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0459 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 51 32 6 36 2 15 12 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3803 ordered_query2150 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0432 (by decide +kernel) )) scalar036_00)

theorem coefficient_0437_1732 :
    rowColumnCheck integerGrams directData pair0437 1732 = true :=
  row_decoded_column integerGrams directData pair0437 pair1732 1732 pair_query1732.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0437 pair1732 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0437
    pair1732 6 56 34 49 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0437.permutations pair_query1732.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0437 pair1732 437 1732 189 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0437 pair_query1732 holo_map189
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 34 49 56 168 2 2 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0436 ordered_query3339 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 49
    34 56 21 2 3 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0451 ordered_query2334 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 34 49 6 21 2 16 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3786
    ordered_query3289 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0460 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 49 34 6 168 2 15 11 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3801 ordered_query2284 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0431 (by decide +kernel) )) scalar036_00)

theorem coefficient_0438_0192 :
    rowColumnCheck integerGrams directData pair0438 192 = true :=
  row_decoded_column integerGrams directData pair0438 pair0192 192 pair_query0192.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0438 pair0192 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0438
    pair0192 6 57 2 61 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0438.permutations pair_query0192.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0438 pair0192 438 192 156 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0438 pair_query0192 holo_map156
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 2 61 57 4 1 12 19 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0404 ordered_query4144 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0499 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 61 2 57 152 2 2 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0463 ordered_query0191 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 2 61 6 152 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3821
    ordered_query4093 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 61 2 6 4 1 9 2 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3880 ordered_query0140 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0362 (by decide +kernel)
    )) scalar036_02)

theorem coefficient_0438_0317 :
    rowColumnCheck integerGrams directData pair0438 317 = true :=
  row_decoded_column integerGrams directData pair0438 pair0317 317 pair_query0317.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0438 pair0317 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0438
    pair0317 6 57 4 59 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0438.permutations pair_query0317.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0438 pair0317 438 317 156 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0438 pair_query0317 holo_map156
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 4 59 57 136 1 11 19 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0406 ordered_query4010 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0459 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 59 4 57 20 2 3 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0461 ordered_query0325 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 4 59 6 20 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3823
    ordered_query3959 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 59 4 6 136 1 9 1 40 1
    1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3878 ordered_query0274 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0361
    (by decide +kernel) )) scalar036_02)

theorem coefficient_0438_0380 :
    rowColumnCheck integerGrams directData pair0438 380 = true :=
  row_decoded_column integerGrams directData pair0438 pair0380 380 pair_query0380.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0438 pair0380 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0438 pair0380 6 57 5 60 0 0 0 0 0 pair_query0438.permutations pair_query0380.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0438 pair0380 438 380 156 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0438 pair_query0380 holo_map156 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 5
    60 57 128 1 21 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0407 ordered_query4077 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0859 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 60 5 57 28 3 3 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0462 ordered_query0392 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 5 60 6 28 3 7 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3824 ordered_query4026 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 60 5 6 128 1 9 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3879 ordered_query0341 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0391 (by decide +kernel) )) scalar065_10)

theorem coefficient_0438_0438 :
    rowColumnCheck integerGrams directData pair0438 438 = true :=
  row_decoded_column integerGrams directData pair0438 pair0438 438 pair_query0438.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0438 pair0438 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0438 pair0438 6 57 6 57 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0438.permutations
    pair_query0438.permutations (row_hnum_of_cached_queries integerGrams directData pair0438 pair0438 438 438 156 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0438
    pair_query0438 holo_map156 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 57 57 0 0 6 57 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0408 ordered_query3876 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0459 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 57 6 57 156 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0459 ordered_query0459 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 6 57 6 156 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query3825 ordered_query3825 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57
    57 6 6 0 0 57 6 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3876 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3825 (by decide +kernel) )) scalar036_03)

theorem coefficient_0438_0499 :
    rowColumnCheck integerGrams directData pair0438 499 = true :=
  row_decoded_column integerGrams directData pair0438 pair0499 499 pair_query0499.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0438 pair0499 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0438 pair0499 6 57 7 58 0 0 0 0 0 pair_query0438.permutations pair_query0499.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0438 pair0499 438 499 156 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0438 pair_query0499 holo_map156 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 7
    58 57 8 1 21 19 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0409 ordered_query3943 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0859 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 58 7 57 148 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0460 ordered_query0526 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0056
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 7 58 6 148 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3826 ordered_query3892 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 58 7 6 8 1 9 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3877 ordered_query0475 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0391 (by decide +kernel) )) scalar065_10)

theorem coefficient_0438_0678 :
    rowColumnCheck integerGrams directData pair0438 678 = true :=
  row_decoded_column integerGrams directData pair0438 pair0678 678 pair_query0678.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0438 pair0678 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0438 pair0678 6 57 10 63 0 0 0 0 0 pair_query0438.permutations pair_query0678.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0438 pair0678 438 678 156 3 2 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0438 pair_query0678 holo_map156 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 10 63
    57 64 1 32 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0412 ordered_query4278 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1299 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 63 10 57 220 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0465 ordered_query0727 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 10 63 6 220 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3829 ordered_query4227 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 63 10 6 64 1 9 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3882 ordered_query0676 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0382 (by decide +kernel) )) scalar065_10)

theorem coefficient_0438_0895 :
    rowColumnCheck integerGrams directData pair0438 895 = true :=
  row_decoded_column integerGrams directData pair0438 pair0895 895 pair_query0895.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0438 pair0895 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0438 pair0895 6 57 14 62 0 0 0 0 0 pair_query0438.permutations pair_query0895.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0438 pair0895 438 895 156 3 2 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0438 pair_query0895 holo_map156 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 14 62
    57 68 1 22 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0416 ordered_query4211 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0899 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 62 14 57 216 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0464 ordered_query0995 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 14 62 6 216 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3833 ordered_query4160 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 62 14 6 68 1 9 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3881 ordered_query0944 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0392 (by decide +kernel) )) scalar065_10)

theorem coefficient_0438_1884 :
    rowColumnCheck integerGrams directData pair0438 1884 = true :=
  row_decoded_column integerGrams directData pair0438 pair1884 1884 pair_query1884.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0438 pair1884 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0438 pair1884 6 57 39 51 0 0 0 0 0 pair_query0438.permutations pair_query1884.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0438 pair1884 438 1884 156 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0438 pair_query1884 holo_map156 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    39 51 57 5 2 3 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0441 ordered_query3474 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0105 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 51 39 57 153 2 2 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0453 ordered_query2670 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 39 51 6 153 2 24 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3858 ordered_query3423 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 51 39 6 5 2 24 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3870 ordered_query2619 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) )) scalar065_10)

theorem coefficient_0438_1935 :
    rowColumnCheck integerGrams directData pair0438 1935 = true :=
  row_decoded_column integerGrams directData pair0438 pair1935 1935 pair_query1935.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0438 pair1935 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0438 pair1935 6 57 41 49 0 0 0 0 0 pair_query0438.permutations pair_query1935.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0438 pair1935 438 1935 156 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0438 pair_query1935 holo_map156 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    41 49 57 137 2 2 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0443 ordered_query3340 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0077 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 49 41 57 21 2 3 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0451 ordered_query2804 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 41 49 6 21 2 24 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3860 ordered_query3289 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 49 41 6 137 2 24 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3868 ordered_query2753 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) )) scalar065_10)

theorem coefficient_0439_0256 :
    rowColumnCheck integerGrams directData pair0439 256 = true :=
  row_decoded_column integerGrams directData pair0439 pair0256 256 pair_query0256.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0439 pair0256 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0439 pair0256 6 58 3 61 0 0 0 0 0 pair_query0439.permutations pair_query0256.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0439 pair0256 439 256 148 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0439 pair_query0256 holo_map148 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 3
    61 58 12 2 18 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0405 ordered_query4145 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0520 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 61 3 58 152 2 2 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0463 ordered_query0259 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 3 61 6 152 2 18 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3889 ordered_query4093
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 61 3 6 12 2 7 9 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3947 ordered_query0207 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0205 (by decide +kernel) )) scalar065_10)

theorem coefficient_0439_0318 :
    rowColumnCheck integerGrams directData pair0439 318 = true :=
  row_decoded_column integerGrams directData pair0439 pair0318 318 pair_query0318.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0439 pair0318 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0439 pair0318 6 58 4 60 0 0 0 0 0 pair_query0439.permutations pair_query0318.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0439 pair0318 439 318 148 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0439 pair_query0318 holo_map148 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 4
    60 58 136 1 11 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0406 ordered_query4078 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0479 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 60 4 58 28 3 3 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0462 ordered_query0326 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 4 60 6 28 3 8 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3890 ordered_query4026 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 60 4 6 136 1 29 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3946 ordered_query0274 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1161 (by decide +kernel) )) scalar065_10)

theorem coefficient_0439_0379 :
    rowColumnCheck integerGrams directData pair0439 379 = true :=
  row_decoded_column integerGrams directData pair0439 pair0379 379 pair_query0379.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0439 pair0379 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0439
    pair0379 6 58 5 59 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0439.permutations pair_query0379.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0439 pair0379 439 379 148 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0439 pair_query0379
    holo_map148 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 5 59 58 128 1 21 29 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0407 ordered_query4011 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0869 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    59 5 58 20 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0461 ordered_query0393 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 5 59 6 20 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query3891 ordered_query3959 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 59 5 6 128 1 39 31 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3945 ordered_query0341 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1591 (by decide +kernel) )) scalar036_01)

theorem coefficient_0439_0439 :
    rowColumnCheck integerGrams directData pair0439 439 = true :=
  row_decoded_column integerGrams directData pair0439 pair0439 439 pair_query0439.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0439 pair0439 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0439
    pair0439 6 58 6 58 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0439.permutations pair_query0439.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0439 pair0439 439 439 148 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0439 pair_query0439 holo_map148
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 58 58 0 0 6 58 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0408 ordered_query3944 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0460 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 58 6
    58 148 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0460 ordered_query0460 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 6 58 6 148 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3892
    ordered_query3892 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 58 6 6 0 0 58 6 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3944 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3892 (by decide +kernel) )) scalar056_13)

theorem coefficient_0439_0498 :
    rowColumnCheck integerGrams directData pair0439 498 = true :=
  row_decoded_column integerGrams directData pair0439 pair0498 498 pair_query0498.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0439 pair0498 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0439 pair0498 6 58 7 57 0 0 0 0 0 pair_query0439.permutations pair_query0498.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0439 pair0498 439 498 148 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0439 pair_query0498 holo_map148 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 7
    57 58 8 1 21 9 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0409 ordered_query3877 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0849 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 57 7 58 156 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0459 ordered_query0527 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0040
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 7 57 6 156 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3893 ordered_query3825 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 57 7 6 8 1 19 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3943 ordered_query0475 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0791 (by decide +kernel) )) scalar065_10)

theorem coefficient_0439_0734 :
    rowColumnCheck integerGrams directData pair0439 734 = true :=
  row_decoded_column integerGrams directData pair0439 pair0734 734 pair_query0734.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0439 pair0734 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0439 pair0734 6 58 11 63 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0439.permutations
    pair_query0734.permutations (row_hnum_of_cached_queries integerGrams directData pair0439 pair0734 439 734 148 3 3 5 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0439
    pair_query0734 holo_map148 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 11 63 58 72 2 26 16 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0413 ordered_query4279 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0744 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    63 11 58 220 3 5 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0465 ordered_query0795 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 11 63 6 220 3 9 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3897 ordered_query4227 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58
    63 11 6 72 2 7 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3949 ordered_query0743 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0219 (by decide +kernel) )) scalar056_02)

theorem coefficient_0439_0947 :
    rowColumnCheck integerGrams directData pair0439 947 = true :=
  row_decoded_column integerGrams directData pair0439 pair0947 947 pair_query0947.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0439 pair0947 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0439
    pair0947 6 58 15 62 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0439.permutations pair_query0947.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0439 pair0947 439 947 148 3 3 6 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0439 pair_query0947 holo_map148
    holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 15 62 58 76 2 22 16 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0417 ordered_query4212 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0632 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 62 15 58 216 3 6 4 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0464 ordered_query1063 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0112
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 15 62 6 216 3 9 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3901 ordered_query4160
    mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 62 15 6 76 2 7 27 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3948 ordered_query1011 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0223 (by decide +kernel) )) scalar056_06)

theorem coefficient_0439_1911 :
    rowColumnCheck integerGrams directData pair0439 1911 = true :=
  row_decoded_column integerGrams directData pair0439 pair1911 1911 pair_query1911.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0439 pair1911 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0439
    pair1911 6 58 40 51 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0439.permutations pair_query1911.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0439 pair1911 439 1911 148 3 3 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0439 pair_query1911
    holo_map148 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 40 51 58 13 3 3 15 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0442 ordered_query3475 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    51 40 58 153 2 2 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0453 ordered_query2738 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 40 51 6 153 2 26 11 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3926
    ordered_query3423 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0739 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 51 40 6 13 3 16 10 18 1 1
    23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3937 ordered_query2686 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0439_1936 :
    rowColumnCheck integerGrams directData pair0439 1936 = true :=
  row_decoded_column integerGrams directData pair0439 pair1936 1936 pair_query1936.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0439 pair1936 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0439 pair1936 6 58 41 50 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0439.permutations
    pair_query1936.permutations (row_hnum_of_cached_queries integerGrams directData pair0439 pair1936 439 1936 148 3 3 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0439
    pair_query1936 holo_map148 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 41 50 58 137 2 2 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0443 ordered_query3408 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    50 41 58 29 3 3 15 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0452 ordered_query2805 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 41 50 6 29 3 16 10 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3927
    ordered_query3356 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 50 41 6 137 2 26 11 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3936 ordered_query2753 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0739
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0440_0061 :
    rowColumnCheck integerGrams directData pair0440 61 = true :=
  row_decoded_column integerGrams directData pair0440 pair0061 61 pair_query0061.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0440 pair0061 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0440 pair0061 6 59 0 61 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0440.permutations
    pair_query0061.permutations (row_hnum_of_cached_queries integerGrams directData pair0440 pair0061 440 61 20 2 3 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0440
    pair_query0061 holo_map020 holo_dim2 holo_nums2 entry_holo2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 0 61 59 140 2 17 16 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0402 ordered_query4146 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0492 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    61 0 59 152 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0463 ordered_query0059 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 0 61 6 152 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3953 ordered_query4093 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 59 61 0 6 140 2 7 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query4014 ordered_query0006 mixed_map140 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0196 (by decide +kernel) )) scalar063_04)

theorem coefficient_0440_0315 :
    rowColumnCheck integerGrams directData pair0440 315 = true :=
  row_decoded_column integerGrams directData pair0440 pair0315 315 pair_query0315.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0440 pair0315 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0440 pair0315 6 59 4 57 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0440.permutations
    pair_query0315.permutations (row_hnum_of_cached_queries integerGrams directData pair0440 pair0315 440 315 20 2 3 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0440
    pair_query0315 holo_map020 holo_dim2 holo_nums2 entry_holo2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 4 57 59 136 1 11 9 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0406 ordered_query3878 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0449 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    57 4 59 156 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0459 ordered_query0327 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 4 57 6 156 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3957
    ordered_query3825 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 57 4 6 136 1 19 1 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query4010 ordered_query0274 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0761
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0440_0378 :
    rowColumnCheck integerGrams directData pair0440 378 = true :=
  row_decoded_column integerGrams directData pair0440 pair0378 378 pair_query0378.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0440 pair0378 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0440 pair0378 6 59 5 58 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0440.permutations
    pair_query0378.permutations (row_hnum_of_cached_queries integerGrams directData pair0440 pair0378 440 378 20 2 3 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0440
    pair_query0378 holo_map020 holo_dim2 holo_nums2 entry_holo2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 5 58 59 128 1 21 39 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0407 ordered_query3945 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0879 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 58 5 59 148 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0460 ordered_query0394 mixed_map148
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 5 58 6 148 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3958 ordered_query3892 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 59 58 5 6 128 1 29 31 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4011 ordered_query0341 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1191 (by decide +kernel) )) scalar063_00)

theorem coefficient_0440_0440 :
    rowColumnCheck integerGrams directData pair0440 440 = true :=
  row_decoded_column integerGrams directData pair0440 pair0440 440 pair_query0440.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0440 pair0440 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0440
    pair0440 6 59 6 59 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0440.permutations pair_query0440.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0440 pair0440 440 440 20 2 3 3 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0440 pair_query0440 holo_map020 holo_dim2
    holo_nums2 entry_holo2_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 59 59 0 0 6 59 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0408
    ordered_query4012 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0461 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 59 6 59 20 2 3 3 28 1
    1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0461 ordered_query0461 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 6 59 6 20 2 12 12 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3959
    ordered_query3959 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 59 6 6 0 0 59 6 67 1
    1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query4012 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3959 (by decide +kernel) )) scalar063_06)

theorem coefficient_0440_0501 :
    rowColumnCheck integerGrams directData pair0440 501 = true :=
  row_decoded_column integerGrams directData pair0440 pair0501 501 pair_query0501.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0440 pair0501 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0440 pair0501 6 59 7 60 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0440.permutations
    pair_query0501.permutations (row_hnum_of_cached_queries integerGrams directData pair0440 pair0501 440 501 20 2 3 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0440
    pair_query0501 holo_map020 holo_dim2 holo_nums2 entry_holo2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 7 60 59 8 1 21 39 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0409 ordered_query4079 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0879 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    60 7 59 28 3 3 4 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0462 ordered_query0528 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 7 60 6 28 3 9 10 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3960
    ordered_query4026 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 60 7 6 8 1 29 31 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4013 ordered_query0475 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1191
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0440_0563 :
    rowColumnCheck integerGrams directData pair0440 563 = true :=
  row_decoded_column integerGrams directData pair0440 pair0563 563 pair_query0563.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0440 pair0563 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0440 pair0563 6 59 8 63 0 0 0 0 0 pair_query0440.permutations pair_query0563.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0440 pair0563 440 563 20 2 3 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0440 pair_query0563 holo_map020 holo_dim2 holo_nums2 entry_holo2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 8 63
    59 200 2 25 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0410 ordered_query4280 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0716 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 63 8 59 220 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0465 ordered_query0595 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 8 63 6 220 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3961 ordered_query4227 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 63 8 6 200 2 7 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4016 ordered_query0542 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0216 (by decide +kernel) )) scalar065_10)

theorem coefficient_0440_0788 :
    rowColumnCheck integerGrams directData pair0440 788 = true :=
  row_decoded_column integerGrams directData pair0440 pair0788 788 pair_query0788.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0440 pair0788 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0440 pair0788 6 59 12 62 0 0 0 0 0 pair_query0440.permutations pair_query0788.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0440 pair0788 440 788 20 2 3 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0440 pair_query0788 holo_map020 holo_dim2 holo_nums2 entry_holo2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 12 62
    59 204 2 21 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0414 ordered_query4213 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0604 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 62 12 59 216 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0464 ordered_query0863 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 12 62 6 216 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3965 ordered_query4160 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 62 12 6 204 2 7 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4015 ordered_query0810 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0220 (by decide +kernel) )) scalar065_10)

theorem coefficient_0440_1194 :
    rowColumnCheck integerGrams directData pair0440 1194 = true :=
  row_decoded_column integerGrams directData pair0440 pair1194 1194 pair_query1194.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0440 pair1194 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0440 pair1194 6 59 20 64 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0440.permutations
    pair_query1194.permutations (row_hnum_of_cached_queries integerGrams directData pair0440 pair1194 440 1194 20 2 3 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0440
    pair_query1194 holo_map020 holo_dim2 holo_nums2 entry_holo2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 20 64 59 138 2 2 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0422 ordered_query4347 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    64 20 59 158 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0466 ordered_query1399 mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 20 64 6 158 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3973
    ordered_query4294 mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 64 20 6 138 2 7 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4017 ordered_query1346 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0207
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0440_1496 :
    rowColumnCheck integerGrams directData pair0440 1496 = true :=
  row_decoded_column integerGrams directData pair0440 pair1496 1496 pair_query1496.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0440 pair1496 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0440 pair1496 6 59 27 65 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0440.permutations
    pair_query1496.permutations (row_hnum_of_cached_queries integerGrams directData pair0440 pair1496 440 1496 20 2 3 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0440
    pair_query1496 holo_map020 holo_dim2 holo_nums2 entry_holo2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 27 65 59 170 2 2 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0429 ordered_query4414 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    65 27 59 190 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0467 ordered_query1868 mixed_map190 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 27 65 6 190 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3980
    ordered_query4361 mixed_map190 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 65 27 6 170 2 7 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4018 ordered_query1815 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0207
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0440_1749 :
    rowColumnCheck integerGrams directData pair0440 1749 = true :=
  row_decoded_column integerGrams directData pair0440 pair1749 1749 pair_query1749.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0440 pair1749 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0440 pair1749 6 59 34 66 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0440.permutations
    pair_query1749.permutations (row_hnum_of_cached_queries integerGrams directData pair0440 pair1749 440 1749 20 2 3 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0440
    pair_query1749 holo_map020 holo_dim2 holo_nums2 entry_holo2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 34 66 59 168 2 2 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0436 ordered_query4481 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0072 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 66 34 59 188 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0468 ordered_query2337 First066Data.first066_mixed_map188
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 34 66 6 188 4 3 5 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3987 ordered_query4428 First066Data.first066_mixed_map188 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 59 66 34 6 168 2 7 11 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4019 ordered_query2284
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0207 (by decide +kernel) )) scalar063_05)

theorem coefficient_0440_1827 :
    rowColumnCheck integerGrams directData pair0440 1827 = true :=
  row_decoded_column integerGrams directData pair0440 pair1827 1827 pair_query1827.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0440 pair1827 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0440 pair1827 6 59 37 51 0 0 0 0 0 pair_query0440.permutations pair_query1827.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0440 pair1827 440 1827 20 2 3 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0440 pair_query1827 holo_map020 holo_dim2 holo_nums2 entry_holo2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    37 51 59 141 3 2 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0439 ordered_query3476 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0051 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 51 37 59 153 2 2 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0453 ordered_query2538 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 37 51 6 153 2 25 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3990 ordered_query3423 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 51 37 6 141 3 16 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4004 ordered_query2485 mixed_map141
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) )) scalar065_10)

theorem coefficient_0440_1933 :
    rowColumnCheck integerGrams directData pair0440 1933 = true :=
  row_decoded_column integerGrams directData pair0440 pair1933 1933 pair_query1933.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0440 pair1933 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0440 pair1933 6 59 41 47 0 0 0 0 0 pair_query0440.permutations pair_query1933.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0440 pair1933 440 1933 20 2 3 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0440 pair_query1933 holo_map020 holo_dim2 holo_nums2 entry_holo2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    41 47 59 137 2 2 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0443 ordered_query3208 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0076 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 47 41 59 157 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0449 ordered_query2806 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 41 47 6 157 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3994 ordered_query3155 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 47 41 6 137 2 25 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4000 ordered_query2753 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) )) scalar065_10)

theorem coefficient_0440_1964 :
    rowColumnCheck integerGrams directData pair0440 1964 = true :=
  row_decoded_column integerGrams directData pair0440 pair1964 1964 pair_query1964.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0440 pair1964 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0440 pair1964 6 59 42 53 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0440.permutations
    pair_query1964.permutations (row_hnum_of_cached_queries integerGrams directData pair0440 pair1964 440 1964 20 2 3 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0440
    pair_query1964 holo_map020 holo_dim2 holo_nums2 entry_holo2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 42 53 59 201 3 6 15 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0444 ordered_query3610 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    53 42 59 221 3 5 15 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0455 ordered_query2873 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 42 53 6 221 3 16 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3995 ordered_query3557 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59
    53 42 6 201 3 16 12 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4006 ordered_query2820 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0300 (by decide +kernel) )) scalar063_02)

theorem coefficient_0440_1987 :
    rowColumnCheck integerGrams directData pair0440 1987 = true :=
  row_decoded_column integerGrams directData pair0440 pair1987 1987 pair_query1987.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0440 pair1987 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0440
    pair1987 6 59 43 52 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0440.permutations pair_query1987.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0440 pair1987 440 1987 20 2 3 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0440 pair_query1987 holo_map020
    holo_dim2 holo_nums2 entry_holo2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 43 52 59 205 3 5 15 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0445 ordered_query3543 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 52 43 59 217 3 6 15 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0454 ordered_query2940 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 43 52 6 217 3 16 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3996 ordered_query3490
    mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 52 43 6 205 3 16 13 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4005 ordered_query2887 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0441_0127 :
    rowColumnCheck integerGrams directData pair0441 127 = true :=
  row_decoded_column integerGrams directData pair0441 pair0127 127 pair_query0127.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0441 pair0127 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0441 pair0127 6 60 1 61 0 0 0 0 0 pair_query0441.permutations pair_query0127.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0441 pair0127 441 127 28 3 3 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0441 pair_query0127 holo_map028 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 1 61
    60 132 2 18 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0403 ordered_query4147 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0520 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 61 1 60 152 2 2 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0463 ordered_query0127 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 1 61 6 152 2 19 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4021 ordered_query4093
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 61 1 6 132 2 7 9 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4081 ordered_query0073 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0205 (by decide +kernel) )) scalar065_10)

theorem coefficient_0441_0316 :
    rowColumnCheck integerGrams directData pair0441 316 = true :=
  row_decoded_column integerGrams directData pair0441 pair0316 316 pair_query0316.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0441 pair0316 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0441 pair0316 6 60 4 58 0 0 0 0 0 pair_query0441.permutations pair_query0316.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0441 pair0316 441 316 28 3 3 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0441 pair_query0316 holo_map028 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 4 58
    60 136 1 11 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0406 ordered_query3946 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0469 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 58 4 60 148 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0460 ordered_query0328 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 4 58 6 148 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4024 ordered_query3892 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 58 4 6 136 1 39 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4078 ordered_query0274 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1561 (by decide +kernel) )) scalar065_10)

theorem coefficient_0441_0377 :
    rowColumnCheck integerGrams directData pair0441 377 = true :=
  row_decoded_column integerGrams directData pair0441 pair0377 377 pair_query0377.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0441 pair0377 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0441 pair0377 6 60 5 57 0 0 0 0 0 pair_query0441.permutations pair_query0377.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0441 pair0377 441 377 28 3 3 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0441 pair_query0377 holo_map028 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 5 57
    60 128 1 21 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0407 ordered_query3879 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0849 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 57 5 60 156 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0459 ordered_query0395 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 5 57 6 156 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4025 ordered_query3825 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 57 5 6 128 1 19 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4077 ordered_query0341 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0791 (by decide +kernel) )) scalar065_10)

theorem coefficient_0441_0441 :
    rowColumnCheck integerGrams directData pair0441 441 = true :=
  row_decoded_column integerGrams directData pair0441 pair0441 441 pair_query0441.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0441 pair0441 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0441
    pair0441 6 60 6 60 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0441.permutations pair_query0441.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0441 pair0441 441 441 28 3 3 3 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0441 pair_query0441 holo_map028 holo_dim3
    holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 60 60 0 0 6 60 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0408
    ordered_query4080 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0462 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 60 6 60 28 3 3 3 18 1
    1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0462 ordered_query0462 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0057
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 6 60 6 28 3 10 10 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query4026 ordered_query4026 mixed_map028
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 60 6 6 0 0 60 6 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4080 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4026 (by decide +kernel) ))
    scalar056_13)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
