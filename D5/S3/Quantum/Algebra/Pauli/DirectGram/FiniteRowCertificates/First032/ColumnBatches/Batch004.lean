/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First032/ColumnBatches/Batch004
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First032/ColumnBatches/Batch004.coefficient_1673_1100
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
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

theorem coefficient_1673_1100 :
    rowColumnCheck integerGrams directData pair1673 1100 = true :=
  row_decoded_column integerGrams directData pair1673 pair1100 1100 pair_query1100.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1673 pair1100 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1673 pair1100 32 57 18 65 0 0 0 0 0 pair_query1673.permutations pair_query1100.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1673 pair1100 1673 1100 184 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1673 pair_query1100 holo_map184 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    18 65 57 34 1 32 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2162 ordered_query4412 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1299 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 32 65 18 57 154 3 6 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2209 ordered_query1263 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 18 65 32 154 3 7 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3837 ordered_query4387
    First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 65 18 32 34 1 9 22 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query3884 ordered_query1238 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0382 (by decide +kernel) )) scalar065_10)

theorem coefficient_1673_1414 :
    rowColumnCheck integerGrams directData pair1673 1414 = true :=
  row_decoded_column integerGrams directData pair1673 pair1414 1414 pair_query1414.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1673 pair1414 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1673 pair1414 32 57 25 64 0 0 0 0 0 pair_query1673.permutations pair_query1414.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1673 pair1414 1673 1414 184 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1673 pair_query1414 holo_map184 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    25 64 57 2 1 32 19 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2169 ordered_query4345 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1299 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 64 25 57 186 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2208 ordered_query1732 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 25 64 32 186 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3844 ordered_query4320
    First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 64 25 32 2 1 9 22 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3883 ordered_query1707 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0382 (by decide +kernel) )) scalar065_10)

theorem coefficient_1673_1604 :
    rowColumnCheck integerGrams directData pair1673 1604 = true :=
  row_decoded_column integerGrams directData pair1673 pair1604 1604 pair_query1604.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1673 pair1604 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1673
    pair1604 32 57 30 59 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query1673.permutations pair_query1604.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1673 pair1604 1673 1604 184 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1673 pair_query1604 holo_map184
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 30 59 57 136 1 16 19 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query2174 ordered_query4010 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0659 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 59 30 57 48 2 3 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2203 ordered_query2067 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 30 59 32 48 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3849
    ordered_query3985 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 59 30 32 136 1 9 6 40
    1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3878 ordered_query2042 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0366
    (by decide +kernel) )) scalar036_02)

theorem coefficient_1673_1641 :
    rowColumnCheck integerGrams directData pair1673 1641 = true :=
  row_decoded_column integerGrams directData pair1673 pair1641 1641 pair_query1641.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1673 pair1641 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1673 pair1641 32 57 31 60 0 0 0 0 0 pair_query1673.permutations pair_query1641.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1673 pair1641 1673 1641 184 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1673 pair_query1641 holo_map184 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    31 60 57 128 1 26 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2175 ordered_query4077 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1059 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 60 31 57 56 3 3 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2204 ordered_query2134 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 31 60 32 56 3 7 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3850 ordered_query4052
    First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 60 31 32 128 1 9 36 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query3879 ordered_query2109 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0396 (by decide +kernel) )) scalar065_10)

theorem coefficient_1673_1673 :
    rowColumnCheck integerGrams directData pair1673 1673 = true :=
  row_decoded_column integerGrams directData pair1673 pair1673 1673 pair_query1673.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1673 pair1673 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1673 pair1673 32 57 32 57 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query1673.permutations
    pair_query1673.permutations (row_hnum_of_cached_queries integerGrams directData pair1673 pair1673 1673 1673 184 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query1673
    pair_query1673 holo_map184 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 32 57 57 0 0 32 57 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query2176 ordered_query3876 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2201 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 32 57 32 57 184 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query2201 ordered_query2201 First066Data.first066_mixed_map184
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 32 57 32 184 3 7 7 18 1 1 64682748180780454786809397650
    64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query3851 ordered_query3851 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 57 32 32 0 0 57 32 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3876 ordered_query2176
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3851 (by decide +kernel) )) scalar036_03)

theorem coefficient_1673_1708 :
    rowColumnCheck integerGrams directData pair1673 1708 = true :=
  row_decoded_column integerGrams directData pair1673 pair1708 1708 pair_query1708.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1673 pair1708 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1673 pair1708 32 57 33 58 0 0 0 0 0 pair_query1673.permutations pair_query1708.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1673 pair1708 1673 1708 184 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1673 pair_query1708 holo_map184 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    33 58 57 8 1 26 19 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2177 ordered_query3943 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1059 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 58 33 57 176 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2202 ordered_query2268 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 33 58 32 176 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3852 ordered_query3918
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 58 33 32 8 1 9 36 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3877 ordered_query2243 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0396 (by decide +kernel) )) scalar065_10)

theorem coefficient_1673_1889 :
    rowColumnCheck integerGrams directData pair1673 1889 = true :=
  row_decoded_column integerGrams directData pair1673 pair1889 1889 pair_query1889.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1673 pair1889 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1673 pair1889 32 57 39 56 0 0 0 0 0 pair_query1673.permutations pair_query1889.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1673 pair1889 1673 1889 184 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1673 pair_query1889 holo_map184 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    39 56 57 33 2 3 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2183 ordered_query3809 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0105 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 56 39 57 153 2 7 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2200 ordered_query2670 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0217 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 39 56 32 153 2 24 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3858 ordered_query3784 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0688 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 56 39 32 33 2 24 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3875
    ordered_query2645 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) )) scalar065_10)

theorem coefficient_1673_2050 :
    rowColumnCheck integerGrams directData pair1673 2050 = true :=
  row_decoded_column integerGrams directData pair1673 pair2050 2050 pair_query2050.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1673 pair2050 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1673 pair2050 32 57 46 49 0 0 0 0 0 pair_query1673.permutations pair_query2050.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1673 pair2050 1673 2050 184 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1673 pair_query2050 holo_map184 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    46 49 57 137 2 7 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2190 ordered_query3340 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0217 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 49 46 57 49 2 3 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2193 ordered_query3139 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 46 49 32 49 2 24 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3865 ordered_query3315
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 49 46 32 137 2 24 16 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3868 ordered_query3114 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0688 (by decide +kernel) )) scalar065_10)

theorem coefficient_1674_0261 :
    rowColumnCheck integerGrams directData pair1674 261 = true :=
  row_decoded_column integerGrams directData pair1674 pair0261 261 pair_query0261.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1674 pair0261 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1674 pair0261 32 58 3 66 0 0 0 0 0 pair_query1674.permutations pair_query0261.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1674 pair0261 1674 261 176 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1674 pair_query0261 holo_map176 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    3 66 58 40 2 18 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2147 ordered_query4480 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0520 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 66 3 58 152 2 7 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2210 ordered_query0259 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 3 66 32 152 2 18 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3889 ordered_query4454
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0520 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 66 3 32 40 2 7 9 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3952 ordered_query0233 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0205 (by decide +kernel) )) scalar065_10)

theorem coefficient_1674_1148 :
    rowColumnCheck integerGrams directData pair1674 1148 = true :=
  row_decoded_column integerGrams directData pair1674 pair1148 1148 pair_query1148.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1674 pair1148 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1674 pair1148 32 58 19 65 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1674.permutations
    pair_query1148.permutations (row_hnum_of_cached_queries integerGrams directData pair1674 pair1148 1674 1148 176 3 3 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1674
    pair_query1148 holo_map176 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 19 65 58 42 2 26 16 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2163 ordered_query4413 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0744 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    65 19 58 154 3 6 4 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2209 ordered_query1331 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 19 65 32 154 3 9 12 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3905 ordered_query4387 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 65 19 32 42 2 7 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3951 ordered_query1305 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0219 (by decide +kernel) )) scalar056_02)

theorem coefficient_1674_1455 :
    rowColumnCheck integerGrams directData pair1674 1455 = true :=
  row_decoded_column integerGrams directData pair1674 pair1455 1455 pair_query1455.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1674 pair1455 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1674
    pair1455 32 58 26 64 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1674.permutations pair_query1455.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1674 pair1455 1674 1455 176 3 3 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1674 pair_query1455
    holo_map176 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 26 64 58 10 2 26 16 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query2170 ordered_query4346 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0744 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    64 26 58 186 3 6 4 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2208 ordered_query1800 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 26 64 32 186 3 9 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query3912 ordered_query4320 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 64 26 32 10 2 7 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3950 ordered_query1774 mixed_map010 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0219 (by decide +kernel) )) scalar056_06)

theorem coefficient_1674_1605 :
    rowColumnCheck integerGrams directData pair1674 1605 = true :=
  row_decoded_column integerGrams directData pair1674 pair1605 1605 pair_query1605.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1674 pair1605 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1674 pair1605 32 58 30 60 0 0 0 0 0 pair_query1674.permutations pair_query1605.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1674 pair1605 1674 1605 176 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1674 pair_query1605 holo_map176 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    30 60 58 136 1 16 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2174 ordered_query4078 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0679 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 60 30 58 56 3 3 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2204 ordered_query2068 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 30 60 32 56 3 8 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3916 ordered_query4052
    First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 60 30 32 136 1 29 6 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3946 ordered_query2042 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1166 (by decide +kernel) )) scalar065_10)

theorem coefficient_1674_1640 :
    rowColumnCheck integerGrams directData pair1674 1640 = true :=
  row_decoded_column integerGrams directData pair1674 pair1640 1640 pair_query1640.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1674 pair1640 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1674
    pair1640 32 58 31 59 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1674.permutations pair_query1640.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1674 pair1640 1674 1640 176 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1674 pair_query1640
    holo_map176 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 31 59 58 128 1 26 29 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query2175 ordered_query4011 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    59 31 58 48 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2203 ordered_query2135 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 31 59 32 48 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query3917 ordered_query3985 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 59 31 32 128 1 39 36 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3945 ordered_query2109 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1596 (by decide +kernel) )) scalar036_01)

theorem coefficient_1674_1674 :
    rowColumnCheck integerGrams directData pair1674 1674 = true :=
  row_decoded_column integerGrams directData pair1674 pair1674 1674 pair_query1674.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1674 pair1674 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1674
    pair1674 32 58 32 58 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1674.permutations pair_query1674.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1674 pair1674 1674 1674 176 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1674 pair_query1674 holo_map176
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 32 58 58 0 0 32 58 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2176 ordered_query3944 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 58
    32 58 176 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2202 ordered_query2202 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 32 58 32 176 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query3918 ordered_query3918 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 58 32 32 0 0 58 32 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3944 ordered_query2176 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3918 (by decide +kernel) )) scalar056_13)

theorem coefficient_1674_1707 :
    rowColumnCheck integerGrams directData pair1674 1707 = true :=
  row_decoded_column integerGrams directData pair1674 pair1707 1707 pair_query1707.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1674 pair1707 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1674 pair1707 32 58 33 57 0 0 0 0 0 pair_query1674.permutations pair_query1707.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1674 pair1707 1674 1707 176 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1674 pair_query1707 holo_map176 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    33 57 58 8 1 26 9 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2177 ordered_query3877 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 57 33 58 184 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2201 ordered_query2269 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 33 57 32 184 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3919 ordered_query3851
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 57 33 32 8 1 19 36 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3943 ordered_query2243 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0796 (by decide +kernel) )) scalar065_10)

theorem coefficient_1674_1916 :
    rowColumnCheck integerGrams directData pair1674 1916 = true :=
  row_decoded_column integerGrams directData pair1674 pair1916 1916 pair_query1916.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1674 pair1916 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1674
    pair1916 32 58 40 56 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1674.permutations pair_query1916.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1674 pair1916 1674 1916 176 3 3 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1674 pair_query1916
    holo_map176 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 40 56 58 41 3 3 15 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query2184 ordered_query3810 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 32 56 40 58 153 2 7 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2200 ordered_query2738 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0219 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 40 56 32 153 2 26 16 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query3926 ordered_query3784 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0744 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58
    56 40 32 41 3 16 10 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3942 ordered_query2712 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) )) scalar056_05)

theorem coefficient_1674_2051 :
    rowColumnCheck integerGrams directData pair1674 2051 = true :=
  row_decoded_column integerGrams directData pair1674 pair2051 2051 pair_query2051.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1674 pair2051 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1674 pair2051 32 58 46 50 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1674.permutations
    pair_query2051.permutations (row_hnum_of_cached_queries integerGrams directData pair1674 pair2051 1674 2051 176 3 3 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1674
    pair_query2051 holo_map176 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 46 50 58 137 2 7 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2190 ordered_query3408 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0219 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    50 46 58 57 3 3 15 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2194 ordered_query3140 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 46 50 32 57 3 16 10 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3932 ordered_query3382 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 50 46 32 137 2 26 16 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3936 ordered_query3114 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0744 (by decide +kernel) )) scalar056_02)

theorem coefficient_1675_0066 :
    rowColumnCheck integerGrams directData pair1675 66 = true :=
  row_decoded_column integerGrams directData pair1675 pair0066 66 pair_query0066.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1675 pair0066 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1675 pair0066 32 59 0 66 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query1675.permutations
    pair_query0066.permutations (row_hnum_of_cached_queries integerGrams directData pair1675 pair0066 1675 66 48 2 3 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query1675
    pair_query0066 holo_map048 holo_dim2 holo_nums2 entry_holo2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 0 66 59 168 2 17 16 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2144 ordered_query4481 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0492 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 32 66 0 59 152 2 7 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2210 ordered_query0059 First066Data.first066_mixed_map152
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 0 66 32 152 2 17 16 28 1 1 (-3077298693035345688689974194)
    (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query3953 ordered_query4454 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0492 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 59 66 0 32 168 2 7 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query4019 ordered_query0032
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0196 (by decide +kernel) )) scalar063_04)

theorem coefficient_1675_1001 :
    rowColumnCheck integerGrams directData pair1675 1001 = true :=
  row_decoded_column integerGrams directData pair1675 pair1001 1001 pair_query1001.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1675 pair1001 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1675 pair1001 32 59 16 65 0 0 0 0 0 pair_query1675.permutations pair_query1001.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1675 pair1001 1675 1001 48 2 3 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1675 pair_query1001 holo_map048 holo_dim2 holo_nums2 entry_holo2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    16 65 59 170 2 25 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2160 ordered_query4414 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0716 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 65 16 59 154 3 6 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2209 ordered_query1131 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 16 65 32 154 3 8 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3969 ordered_query4387
    First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 65 16 32 170 2 7 20 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4018 ordered_query1104 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0216 (by decide +kernel) )) scalar065_10)

theorem coefficient_1675_1329 :
    rowColumnCheck integerGrams directData pair1675 1329 = true :=
  row_decoded_column integerGrams directData pair1675 pair1329 1329 pair_query1329.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1675 pair1329 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1675 pair1329 32 59 23 64 0 0 0 0 0 pair_query1675.permutations pair_query1329.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1675 pair1329 1675 1329 48 2 3 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1675 pair_query1329 holo_map048 holo_dim2 holo_nums2 entry_holo2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    23 64 59 138 2 25 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2167 ordered_query4347 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0716 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 64 23 59 186 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2208 ordered_query1600 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 23 64 32 186 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3976 ordered_query4320
    First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 64 23 32 138 2 7 20 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4017 ordered_query1573 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0216 (by decide +kernel) )) scalar065_10)

theorem coefficient_1675_1602 :
    rowColumnCheck integerGrams directData pair1675 1602 = true :=
  row_decoded_column integerGrams directData pair1675 pair1602 1602 pair_query1602.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1675 pair1602 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1675 pair1602 32 59 30 57 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1675.permutations
    pair_query1602.permutations (row_hnum_of_cached_queries integerGrams directData pair1675 pair1602 1675 1602 48 2 3 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1675
    pair_query1602 holo_map048 holo_dim2 holo_nums2 entry_holo2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 30 57 59 136 1 16 9 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query2174 ordered_query3878 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0649 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    57 30 59 184 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2201 ordered_query2069 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 30 57 32 184 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3983 ordered_query3851 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 59 57 30 32 136 1 19 6 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query4010 ordered_query2042 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0766 (by decide +kernel) )) scalar063_03)

theorem coefficient_1675_1639 :
    rowColumnCheck integerGrams directData pair1675 1639 = true :=
  row_decoded_column integerGrams directData pair1675 pair1639 1639 pair_query1639.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1675 pair1639 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1675 pair1639 32 59 31 58 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1675.permutations
    pair_query1639.permutations (row_hnum_of_cached_queries integerGrams directData pair1675 pair1639 1675 1639 48 2 3 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1675
    pair_query1639 holo_map048 holo_dim2 holo_nums2 entry_holo2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 31 58 59 128 1 26 39 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2175 ordered_query3945 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1079 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 58 31 59 176 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2202 ordered_query2136
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 31 58 32 176 3 9 10 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3984 ordered_query3918 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 58 31 32 128 1 29 36 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query4011 ordered_query2109 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1196 (by decide +kernel) )) scalar063_00)

theorem coefficient_1675_1675 :
    rowColumnCheck integerGrams directData pair1675 1675 = true :=
  row_decoded_column integerGrams directData pair1675 pair1675 1675 pair_query1675.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1675 pair1675 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1675
    pair1675 32 59 32 59 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1675.permutations pair_query1675.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1675 pair1675 1675 1675 48 2 3 3 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1675 pair_query1675 holo_map048
    holo_dim2 holo_nums2 entry_holo2_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 32 59 59 0 0 32 59 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query2176 ordered_query4012 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2203 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 59
    32 59 48 2 3 3 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2203 ordered_query2203 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 32 59 32 48 2 12 12 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query3985 ordered_query3985 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0348 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 59 59 32 32 0 0 59 32 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query4012 ordered_query2176 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3985 (by decide +kernel) )) scalar063_06)

theorem coefficient_1675_1710 :
    rowColumnCheck integerGrams directData pair1675 1710 = true :=
  row_decoded_column integerGrams directData pair1675 pair1710 1710 pair_query1710.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1675 pair1710 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1675 pair1710 32 59 33 60 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1675.permutations
    pair_query1710.permutations (row_hnum_of_cached_queries integerGrams directData pair1675 pair1710 1675 1710 48 2 3 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1675
    pair_query1710 holo_map048 holo_dim2 holo_nums2 entry_holo2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 33 60 59 8 1 26 39 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query2177 ordered_query4079 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    60 33 59 56 3 3 4 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2204 ordered_query2270 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 33 60 32 56 3 9 10 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885)
    IntegerQuarticData.mixed3 ordered_query3986 ordered_query4052 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 59 60 33 32 8 1 29 36 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4013 ordered_query2243 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1196 (by decide +kernel) )) scalar063_00)

theorem coefficient_1675_1744 :
    rowColumnCheck integerGrams directData pair1675 1744 = true :=
  row_decoded_column integerGrams directData pair1675 pair1744 1744 pair_query1744.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1675 pair1744 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1675 pair1744 32 59 34 61 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1675.permutations
    pair_query1744.permutations (row_hnum_of_cached_queries integerGrams directData pair1675 pair1744 1675 1744 48 2 3 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1675
    pair_query1744 holo_map048 holo_dim2 holo_nums2 entry_holo2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 34 61 59 140 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2178 ordered_query4146 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    61 34 59 188 4 1 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2205 ordered_query2337 First066Data.first066_mixed_map188 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 34 61 32 188 4 3 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3987 ordered_query4119 First066Data.first066_mixed_map188 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0022 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 59 61 34 32 140 2 7 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4014 ordered_query2310 mixed_map140 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0209 (by decide +kernel) )) scalar063_05)

theorem coefficient_1675_1777 :
    rowColumnCheck integerGrams directData pair1675 1777 = true :=
  row_decoded_column integerGrams directData pair1675 pair1777 1777 pair_query1777.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1675 pair1777 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1675 pair1777 32 59 35 62 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1675.permutations
    pair_query1777.permutations (row_hnum_of_cached_queries integerGrams directData pair1675 pair1777 1675 1777 48 2 3 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1675
    pair_query1777 holo_map048 holo_dim2 holo_nums2 entry_holo2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 35 62 59 204 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2179 ordered_query4213 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    62 35 59 252 4 1 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2206 ordered_query2404 First066Data.first066_mixed_map252 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 35 62 32 252 4 3 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3988 ordered_query4186 First066Data.first066_mixed_map252 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0022 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 59 62 35 32 204 2 7 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4015 ordered_query2377 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0209 (by decide +kernel) )) scalar063_05)

theorem coefficient_1675_1809 :
    rowColumnCheck integerGrams directData pair1675 1809 = true :=
  row_decoded_column integerGrams directData pair1675 pair1809 1809 pair_query1809.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1675 pair1809 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1675 pair1809 32 59 36 63 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1675.permutations
    pair_query1809.permutations (row_hnum_of_cached_queries integerGrams directData pair1675 pair1809 1675 1809 48 2 3 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1675
    pair_query1809 holo_map048 holo_dim2 holo_nums2 entry_holo2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 36 63 59 200 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2180 ordered_query4280 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    63 36 59 248 4 1 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2207 ordered_query2471 First066Data.first066_mixed_map248 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 36 63 32 248 4 3 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3989 ordered_query4253 First066Data.first066_mixed_map248 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0022 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 59 63 36 32 200 2 7 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4016 ordered_query2444 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0209 (by decide +kernel) )) scalar063_05)

theorem coefficient_1675_1832 :
    rowColumnCheck integerGrams directData pair1675 1832 = true :=
  row_decoded_column integerGrams directData pair1675 pair1832 1832 pair_query1832.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1675 pair1832 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1675 pair1832 32 59 37 56 0 0 0 0 0 pair_query1675.permutations pair_query1832.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1675 pair1832 1675 1832 48 2 3 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1675 pair_query1832 holo_map048 holo_dim2 holo_nums2 entry_holo2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    32 37 56 59 169 3 2 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2181 ordered_query3811 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0051 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 32 56 37 59 153 2 7 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2200 ordered_query2538 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0216 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 37 56 32 153 2 25 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3990 ordered_query3784 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0716 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 56 37 32 169 3 16 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4009
    ordered_query2511 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) )) scalar065_10)

theorem coefficient_1675_2013 :
    rowColumnCheck integerGrams directData pair1675 2013 = true :=
  row_decoded_column integerGrams directData pair1675 pair2013 2013 pair_query2013.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1675 pair2013 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1675 pair2013 32 59 44 55 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1675.permutations
    pair_query2013.permutations (row_hnum_of_cached_queries integerGrams directData pair1675 pair2013 1675 2013 48 2 3 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1675
    pair_query2013 holo_map048 holo_dim2 holo_nums2 entry_holo2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 44 55 59 171 3 6 15 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2188 ordered_query3744 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    55 44 59 155 3 6 15 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2199 ordered_query3007 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 44 55 32 155 3 16 12 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3997
    ordered_query3717 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 55 44 32 171 3 16 12 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4008 ordered_query2980 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300
    (by decide +kernel) )) scalar063_02)

theorem coefficient_1675_2034 :
    rowColumnCheck integerGrams directData pair1675 2034 = true :=
  row_decoded_column integerGrams directData pair1675 pair2034 2034 pair_query2034.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1675 pair2034 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1675
    pair2034 32 59 45 54 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1675.permutations pair_query2034.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1675 pair2034 1675 2034 48 2 3 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1675 pair_query2034 holo_map048
    holo_dim2 holo_nums2 entry_holo2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 45 54 59 139 3 6 15 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query2189 ordered_query3677 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 54 45 59 187 3 6 15 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2198 ordered_query3074 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 45 54 32 187 3 16 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3998 ordered_query3650
    mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 54 45 32 139 3 16 12 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4007 ordered_query3047 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) )) scalar063_01)

theorem coefficient_1675_2048 :
    rowColumnCheck integerGrams directData pair1675 2048 = true :=
  row_decoded_column integerGrams directData pair1675 pair2048 2048 pair_query2048.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1675 pair2048 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1675 pair2048 32 59 46 47 0 0 0 0 0 pair_query1675.permutations pair_query2048.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1675 pair2048 1675 2048 48 2 3 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1675 pair_query2048 holo_map048 holo_dim2 holo_nums2 entry_holo2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    32 46 47 59 137 2 7 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2190 ordered_query3208 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0216 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 47 46 59 185 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2191 ordered_query3141 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 46 47 32 185 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3999 ordered_query3181
    First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 47 46 32 137 2 25 16 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4000 ordered_query3114 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0716 (by decide +kernel) )) scalar065_10)

theorem coefficient_1676_0132 :
    rowColumnCheck integerGrams directData pair1676 132 = true :=
  row_decoded_column integerGrams directData pair1676 pair0132 132 pair_query0132.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1676 pair0132 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1676 pair0132 32 60 1 66 0 0 0 0 0 pair_query1676.permutations pair_query0132.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1676 pair0132 1676 132 56 3 3 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1676 pair_query0132 holo_map056 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 1 66
    60 160 2 18 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2145 ordered_query4482 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0520 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 66 1 60 152 2 7 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2210 ordered_query0127 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0204 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 1 66 32 152 2 19 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4021 ordered_query4454
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0548 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 66 1 32 160 2 7 9 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4086 ordered_query0099 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0205 (by decide +kernel) )) scalar065_10)

theorem coefficient_1676_1051 :
    rowColumnCheck integerGrams directData pair1676 1051 = true :=
  row_decoded_column integerGrams directData pair1676 pair1051 1051 pair_query1051.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1676 pair1051 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1676
    pair1051 32 60 17 65 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1676.permutations pair_query1051.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1676 pair1051 1676 1051 56 3 3 6 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1676 pair_query1051 holo_map056
    holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 17 65 60 162 2 26 16 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query2161 ordered_query4415 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0744 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 65 17 60 154 3 6 3 18 1
    (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2209 ordered_query1199 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 17 65 32 154 3 10 12 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4037
    ordered_query4387 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 65 17 32 162 2 7 23
    28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4085 ordered_query1171 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0219
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1676_1372 :
    rowColumnCheck integerGrams directData pair1676 1372 = true :=
  row_decoded_column integerGrams directData pair1676 pair1372 1372 pair_query1372.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1676 pair1372 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1676 pair1372 32 60 24 64 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1676.permutations
    pair_query1372.permutations (row_hnum_of_cached_queries integerGrams directData pair1676 pair1372 1676 1372 56 3 3 5 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1676
    pair_query1372 holo_map056 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 24 64 60 130 2 26 16 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2168 ordered_query4348 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0744 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    64 24 60 186 3 6 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2208 ordered_query1668 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 24 64 32 186 3 10 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4044 ordered_query4320 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 60 64 24 32 130 2 7 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4084 ordered_query1640 mixed_map130 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0219 (by decide +kernel) )) scalar056_02)

theorem coefficient_1676_1603 :
    rowColumnCheck integerGrams directData pair1676 1603 = true :=
  row_decoded_column integerGrams directData pair1676 pair1603 1603 pair_query1603.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1676 pair1603 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1676 pair1603 32 60 30 58 0 0 0 0 0 pair_query1676.permutations pair_query1603.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1676 pair1603 1676 1603 56 3 3 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1676 pair_query1603 holo_map056 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 30
    58 60 136 1 16 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2174 ordered_query3946 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0669 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 58 30 60 176 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2202 ordered_query2070 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 30 58 32 176 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4050 ordered_query3918
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 58 30 32 136 1 39 6 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4078 ordered_query2042 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1566 (by decide +kernel) )) scalar065_10)

theorem coefficient_1676_1638 :
    rowColumnCheck integerGrams directData pair1676 1638 = true :=
  row_decoded_column integerGrams directData pair1676 pair1638 1638 pair_query1638.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1676 pair1638 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1676 pair1638 32 60 31 57 0 0 0 0 0 pair_query1676.permutations pair_query1638.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1676 pair1638 1676 1638 56 3 3 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1676 pair_query1638 holo_map056 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 31
    57 60 128 1 26 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2175 ordered_query3879 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 57 31 60 184 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2201 ordered_query2137 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 31 57 32 184 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4051 ordered_query3851
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 57 31 32 128 1 19 36 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query4077 ordered_query2109 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0796 (by decide +kernel) )) scalar065_10)

theorem coefficient_1676_1676 :
    rowColumnCheck integerGrams directData pair1676 1676 = true :=
  row_decoded_column integerGrams directData pair1676 pair1676 1676 pair_query1676.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1676 pair1676 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1676
    pair1676 32 60 32 60 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1676.permutations pair_query1676.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1676 pair1676 1676 1676 56 3 3 3 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1676 pair_query1676 holo_map056
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 32 60 60 0 0 32 60 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2176 ordered_query4080 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2204 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 60
    32 60 56 3 3 3 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2204 ordered_query2204 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 32 60 32 56 3 10 10 18 1 1 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query4052 ordered_query4052 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 60 60 32 32 0 0 60 32 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4080 ordered_query2176 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4052 (by decide +kernel) )) scalar056_13)

theorem coefficient_1676_1709 :
    rowColumnCheck integerGrams directData pair1676 1709 = true :=
  row_decoded_column integerGrams directData pair1676 pair1709 1709 pair_query1709.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1676 pair1709 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1676
    pair1709 32 60 33 59 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1676.permutations pair_query1709.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1676 pair1709 1676 1709 56 3 3 4 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1676 pair_query1709 holo_map056
    holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 33 59 60 8 1 26 29 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query2177 ordered_query4013 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 59 33 60 48 2 3 4 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2203 ordered_query2271 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 33 59 32 48 2 13 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4053
    ordered_query3985 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 59 33 32 8 1 39 36 40
    1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4079 ordered_query2243 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1596
    (by decide +kernel) )) scalar036_01)

theorem coefficient_1676_1861 :
    rowColumnCheck integerGrams directData pair1676 1861 = true :=
  row_decoded_column integerGrams directData pair1676 pair1861 1861 pair_query1861.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1676 pair1861 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1676 pair1861 32 60 38 56 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1676.permutations
    pair_query1861.permutations (row_hnum_of_cached_queries integerGrams directData pair1676 pair1861 1676 1861 56 3 3 8 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1676
    pair_query1861 holo_map056 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 38 56 60 161 3 3 15 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2182 ordered_query3812 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 32 56 38 60 153 2 7 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2200 ordered_query2606 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 38 56 32 153 2 27 16 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query4058 ordered_query3784 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0772 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60
    56 38 32 161 3 16 10 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4076 ordered_query2578 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) )) scalar056_01)

theorem coefficient_1676_2049 :
    rowColumnCheck integerGrams directData pair1676 2049 = true :=
  row_decoded_column integerGrams directData pair1676 pair2049 2049 pair_query2049.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1676 pair2049 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1676
    pair2049 32 60 46 48 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1676.permutations pair_query2049.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1676 pair2049 1676 2049 56 3 3 7 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1676 pair_query2049 holo_map056
    holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 46 48 60 137 2 7 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query2190 ordered_query3276 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 48 46 60 177 3 3 15 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2192 ordered_query3142 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 46 48 32 177 3 16 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4066
    ordered_query3248 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 48 46 32 137 2 27 16
    28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4068 ordered_query3114 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0772
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1677_0447 :
    rowColumnCheck integerGrams directData pair1677 447 = true :=
  row_decoded_column integerGrams directData pair1677 pair0447 447 pair_query0447.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1677 pair0447 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1677
    pair0447 32 61 6 66 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1677.permutations pair_query0447.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1677 pair0447 1677 447 188 4 1 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1677 pair_query0447 holo_map188
    holo_dim4 holo_nums4 entry_holo4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 6 66 61 36 2 12 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2150 ordered_query4483 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0352 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 66
    6 61 152 2 7 2 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2210 ordered_query0463 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0198 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 6 66 32 152 2 11 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030
    IntegerQuarticData.mixed2 ordered_query4093 ordered_query4454 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0324 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 66 6 32 36 2 7 3 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4153 ordered_query0434 First066Data.first066_mixed_map036
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0199 (by decide +kernel) )) scalar036_00)

theorem coefficient_1677_1677 :
    rowColumnCheck integerGrams directData pair1677 1677 = true :=
  row_decoded_column integerGrams directData pair1677 pair1677 1677 pair_query1677.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1677 pair1677 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1677
    pair1677 32 61 32 61 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1677.permutations pair_query1677.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1677 pair1677 1677 1677 188 4 1 1 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1677 pair_query1677 holo_map188
    holo_dim4 holo_nums4 entry_holo4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 32 61 61 0 0 32 61 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query2176 ordered_query4148 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 61
    32 61 188 4 1 1 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2205 ordered_query2205 First066Data.first066_mixed_map188 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 32 61 32 188 4 4 4 6 1 1 15576839471164381290485760792 15576839471164381290485760792
    IntegerQuarticData.mixed4 ordered_query4119 ordered_query4119 First066Data.first066_mixed_map188 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0028 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 61 32 32 0 0 61 32 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query4148 ordered_query2176 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4119 (by decide +kernel) )) scalar036_04)

theorem coefficient_1677_1742 :
    rowColumnCheck integerGrams directData pair1677 1742 = true :=
  row_decoded_column integerGrams directData pair1677 pair1742 1742 pair_query1742.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1677 pair1742 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1677
    pair1742 32 61 34 59 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1677.permutations pair_query1742.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1677 pair1742 1677 1742 188 4 1 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1677 pair_query1742 holo_map188
    holo_dim4 holo_nums4 entry_holo4_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 34 59 61 140 2 4 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2178 ordered_query4014 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 59 34 61 48 2 3 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2203 ordered_query2339 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 34 59 32 48 2 14 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4121
    ordered_query3985 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0404 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 59 34 32 140 2 16 13
    28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4146 ordered_query2310 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0461
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1678_0681 :
    rowColumnCheck integerGrams directData pair1678 681 = true :=
  row_decoded_column integerGrams directData pair1678 pair0681 681 pair_query0681.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1678 pair0681 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1678
    pair0681 32 62 10 66 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1678.permutations pair_query0681.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1678 pair0681 1678 681 252 4 1 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1678 pair_query0681 holo_map252
    holo_dim4 holo_nums4 entry_holo4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 10 66 62 100 2 12 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2154 ordered_query4484 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0352 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 66
    10 62 152 2 7 3 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2210 ordered_query0732 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 10 66 32 152 2 12 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030
    IntegerQuarticData.mixed2 ordered_query4164 ordered_query4454 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0352 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 62 66 10 32 100 2 7 3 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4220 ordered_query0702 First066Data.first066_mixed_map100
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0199 (by decide +kernel) )) scalar036_00)

theorem coefficient_1678_1678 :
    rowColumnCheck integerGrams directData pair1678 1678 = true :=
  row_decoded_column integerGrams directData pair1678 pair1678 1678 pair_query1678.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1678 pair1678 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1678
    pair1678 32 62 32 62 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1678.permutations pair_query1678.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1678 pair1678 1678 1678 252 4 1 1 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1678 pair_query1678 holo_map252
    holo_dim4 holo_nums4 entry_holo4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 32 62 62 0 0 32 62 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query2176 ordered_query4216 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 62
    32 62 252 4 1 1 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2206 ordered_query2206 First066Data.first066_mixed_map252 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 32 62 32 252 4 4 4 6 1 1 15576839471164381290485760792 15576839471164381290485760792
    IntegerQuarticData.mixed4 ordered_query4186 ordered_query4186 First066Data.first066_mixed_map252 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0028 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 62 62 32 32 0 0 62 32 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query4216 ordered_query2176 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4186 (by decide +kernel) )) scalar036_04)

theorem coefficient_1678_1774 :
    rowColumnCheck integerGrams directData pair1678 1774 = true :=
  row_decoded_column integerGrams directData pair1678 pair1774 1774 pair_query1774.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1678 pair1774 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1678
    pair1774 32 62 35 59 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1678.permutations pair_query1774.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1678 pair1774 1678 1774 252 4 1 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1678 pair_query1774 holo_map252
    holo_dim4 holo_nums4 entry_holo4_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 35 59 62 204 2 4 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2179 ordered_query4015 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 59 35 62 48 2 3 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2203 ordered_query2407 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 35 59 32 48 2 15 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4189
    ordered_query3985 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0432 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 59 35 32 204 2 16 13
    28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4213 ordered_query2377 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0461
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1679_0899 :
    rowColumnCheck integerGrams directData pair1679 899 = true :=
  row_decoded_column integerGrams directData pair1679 pair0899 899 pair_query0899.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1679 pair0899 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1679
    pair0899 32 63 14 66 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1679.permutations pair_query0899.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1679 pair0899 1679 899 248 4 1 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1679 pair_query0899 holo_map248
    holo_dim4 holo_nums4 entry_holo4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 14 66 63 96 2 12 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2158 ordered_query4485 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0352 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 66
    14 63 152 2 7 4 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2210 ordered_query1001 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 14 66 32 152 2 13 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030
    IntegerQuarticData.mixed2 ordered_query4235 ordered_query4454 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0380 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 63 66 14 32 96 2 7 3 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4287 ordered_query0970 First066Data.first066_mixed_map096
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0199 (by decide +kernel) )) scalar036_00)

theorem coefficient_1679_1679 :
    rowColumnCheck integerGrams directData pair1679 1679 = true :=
  row_decoded_column integerGrams directData pair1679 pair1679 1679 pair_query1679.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1679 pair1679 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1679
    pair1679 32 63 32 63 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1679.permutations pair_query1679.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1679 pair1679 1679 1679 248 4 1 1 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1679 pair_query1679 holo_map248
    holo_dim4 holo_nums4 entry_holo4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 32 63 63 0 0 32 63 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query2176 ordered_query4284 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 63
    32 63 248 4 1 1 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2207 ordered_query2207 First066Data.first066_mixed_map248 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 32 63 32 248 4 4 4 6 1 1 15576839471164381290485760792 15576839471164381290485760792
    IntegerQuarticData.mixed4 ordered_query4253 ordered_query4253 First066Data.first066_mixed_map248 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0028 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 63 63 32 32 0 0 63 32 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query4284 ordered_query2176 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4253 (by decide +kernel) )) scalar036_04)

theorem coefficient_1679_1805 :
    rowColumnCheck integerGrams directData pair1679 1805 = true :=
  row_decoded_column integerGrams directData pair1679 pair1805 1805 pair_query1805.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1679 pair1805 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1679
    pair1805 32 63 36 59 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1679.permutations pair_query1805.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1679 pair1805 1679 1805 248 4 1 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1679 pair_query1805 holo_map248
    holo_dim4 holo_nums4 entry_holo4_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 36 59 63 200 2 4 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2180 ordered_query4016 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 59 36 63 48 2 3 7 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2203 ordered_query2475 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 36 59 32 48 2 16 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4257
    ordered_query3985 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0460 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 59 36 32 200 2 16 13
    28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4280 ordered_query2444 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0461
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1680_0196 :
    rowColumnCheck integerGrams directData pair1680 196 = true :=
  row_decoded_column integerGrams directData pair1680 pair0196 196 pair_query0196.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1680 pair0196 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1680 pair0196 32 64 2 65 0 0 0 0 0 pair_query1680.permutations pair_query0196.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1680 pair0196 1680 196 186 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1680 pair_query0196 holo_map186 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    2 65 64 32 1 12 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2146 ordered_query4419 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0509 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 65 2 64 154 3 6 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2209 ordered_query0198 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 2 65 32 154 3 11 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4290 ordered_query4387
    First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 65 2 32 32 1 39 2 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4353 ordered_query0166 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1562 (by decide +kernel) )) scalar065_10)

theorem coefficient_1680_1101 :
    rowColumnCheck integerGrams directData pair1680 1101 = true :=
  row_decoded_column integerGrams directData pair1680 pair1101 1101 pair_query1101.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1680 pair1101 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1680
    pair1101 32 64 18 66 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1680.permutations pair_query1101.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1680 pair1101 1680 1101 186 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1680 pair_query1101
    holo_map186 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 18 66 64 34 1 32 39 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query2162 ordered_query4486 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1319 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 32 66 18 64 152 2 7 5 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2210 ordered_query1270 First066Data.first066_mixed_map152
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 18 66 32 152 2 14 16 28 1 1 9364787608797905409387662400
    9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4306 ordered_query4454 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0408 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 66 18 32 34 1 29 22 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4354 ordered_query1238
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1182 (by decide +kernel) )) scalar036_01)

theorem coefficient_1680_1324 :
    rowColumnCheck integerGrams directData pair1680 1324 = true :=
  row_decoded_column integerGrams directData pair1680 pair1324 1324 pair_query1324.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1680 pair1324 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1680 pair1324 32 64 23 59 0 0 0 0 0 pair_query1680.permutations pair_query1324.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1680 pair1324 1680 1324 186 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1680 pair_query1324 holo_map186 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    23 59 64 138 2 25 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2167 ordered_query4017 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0707 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 59 23 64 48 2 3 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2203 ordered_query1605 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 23 59 32 48 2 19 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4311 ordered_query3985
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 59 23 32 138 2 16 20 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4347 ordered_query1573 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0468 (by decide +kernel) )) scalar065_10)

theorem coefficient_1680_1368 :
    rowColumnCheck integerGrams directData pair1680 1368 = true :=
  row_decoded_column integerGrams directData pair1680 pair1368 1368 pair_query1368.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1680 pair1368 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1680 pair1368 32 64 24 60 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1680.permutations
    pair_query1368.permutations (row_hnum_of_cached_queries integerGrams directData pair1680 pair1368 1680 1368 186 3 6 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1680
    pair_query1368 holo_map186 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 24 60 64 130 2 26 7 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2168 ordered_query4084 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0735 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    60 24 64 56 3 3 5 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2204 ordered_query1672 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 24 60 32 56 3 13 10 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4312 ordered_query4052 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 64 60 24 32 130 2 16 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4348 ordered_query1640 mixed_map130 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0471 (by decide +kernel) )) scalar056_02)

theorem coefficient_1680_1407 :
    rowColumnCheck integerGrams directData pair1680 1407 = true :=
  row_decoded_column integerGrams directData pair1680 pair1407 1407 pair_query1407.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1680 pair1407 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1680 pair1407 32 64 25 57 0 0 0 0 0 pair_query1680.permutations pair_query1407.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1680 pair1407 1680 1407 186 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1680 pair_query1407 holo_map186 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    25 57 64 2 1 32 9 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2169 ordered_query3883 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1289 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 57 25 64 184 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2201 ordered_query1739 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 25 57 32 184 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4313 ordered_query3851
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 57 25 32 2 1 19 22 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4345 ordered_query1707 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0782 (by decide +kernel) )) scalar065_10)

theorem coefficient_1680_1449 :
    rowColumnCheck integerGrams directData pair1680 1449 = true :=
  row_decoded_column integerGrams directData pair1680 pair1449 1449 pair_query1449.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1680 pair1449 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1680
    pair1449 32 64 26 58 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1680.permutations pair_query1449.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1680 pair1449 1680 1449 186 3 6 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1680 pair_query1449
    holo_map186 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 26 58 64 10 2 26 7 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query2170 ordered_query3950 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0735 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 58 26 64 176 3 3 5 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2202 ordered_query1806 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 26 58 32 176 3 13 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4314
    ordered_query3918 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 58 26 32 10 2 16 23
    28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4346 ordered_query1774 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0471
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1680_1680 :
    rowColumnCheck integerGrams directData pair1680 1680 = true :=
  row_decoded_column integerGrams directData pair1680 pair1680 1680 pair_query1680.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1680 pair1680 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1680
    pair1680 32 64 32 64 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1680.permutations pair_query1680.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1680 pair1680 1680 1680 186 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1680 pair_query1680 holo_map186
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 32 64 64 0 0 32 64 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2176 ordered_query4352 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 64
    32 64 186 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2208 ordered_query2208 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 32 64 32 186 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query4320 ordered_query4320 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 64 64 32 32 0 0 64 32 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4352 ordered_query2176 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4320 (by decide +kernel) )) scalar056_13)

theorem coefficient_1680_1888 :
    rowColumnCheck integerGrams directData pair1680 1888 = true :=
  row_decoded_column integerGrams directData pair1680 pair1888 1888 pair_query1888.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1680 pair1888 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1680
    pair1888 32 64 39 55 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1680.permutations pair_query1888.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1680 pair1888 1680 1888 186 3 6 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1680 pair_query1888
    holo_map186 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 39 55 64 33 2 3 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query2183 ordered_query3749 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0106 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 32 55 39 64 155 3 6 14 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2199 ordered_query2677 mixed_map155 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 39 55 32 155 3 17 12 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query4327 ordered_query3717 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64
    55 39 32 33 2 27 12 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4343 ordered_query2645 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0768 (by decide +kernel) )) scalar056_06)

theorem coefficient_1680_2029 :
    rowColumnCheck integerGrams directData pair1680 2029 = true :=
  row_decoded_column integerGrams directData pair1680 pair2029 2029 pair_query2029.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1680 pair2029 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1680 pair2029 32 64 45 49 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1680.permutations
    pair_query2029.permutations (row_hnum_of_cached_queries integerGrams directData pair1680 pair2029 1680 2029 186 3 6 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1680
    pair_query2029 holo_map186 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 45 49 64 139 3 6 14 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2189 ordered_query3347 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    49 45 64 49 2 3 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2193 ordered_query3079 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 45 49 32 49 2 27 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query4333 ordered_query3315 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0768 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 64 49 45 32 139 3 17 12 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4337 ordered_query3047 mixed_map139 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) )) scalar056_01)

theorem coefficient_1681_0195 :
    rowColumnCheck integerGrams directData pair1681 195 = true :=
  row_decoded_column integerGrams directData pair1681 pair0195 195 pair_query0195.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1681 pair0195 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1681 pair0195 32 65 2 64 0 0 0 0 0 pair_query1681.permutations pair_query0195.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1681 pair0195 1681 195 154 3 6 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1681 pair_query0195 holo_map154 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 2
    64 65 32 1 12 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2146 ordered_query4353 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0519 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 64 2 65 186 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2208 ordered_query0199 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 2 64 32 186 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4357 ordered_query4320
    First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 64 2 32 32 1 29 2 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4419 ordered_query0166 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1162 (by decide +kernel) )) scalar065_10)

theorem coefficient_1681_0995 :
    rowColumnCheck integerGrams directData pair1681 995 = true :=
  row_decoded_column integerGrams directData pair1681 pair0995 995 pair_query0995.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1681 pair0995 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1681 pair0995 32 65 16 59 0 0 0 0 0 pair_query1681.permutations pair_query0995.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1681 pair0995 1681 995 154 3 6 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1681 pair_query0995 holo_map154 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 16
    59 65 170 2 25 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2160 ordered_query4018 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0707 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 59 16 65 48 2 3 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2203 ordered_query1137 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 16 59 32 48 2 18 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4371 ordered_query3985
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 59 16 32 170 2 16 20 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4414 ordered_query1104 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0468 (by decide +kernel) )) scalar065_10)

theorem coefficient_1681_1046 :
    rowColumnCheck integerGrams directData pair1681 1046 = true :=
  row_decoded_column integerGrams directData pair1681 pair1046 1046 pair_query1046.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1681 pair1046 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1681
    pair1046 32 65 17 60 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1681.permutations pair_query1046.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1681 pair1046 1681 1046 154 3 6 3 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1681 pair_query1046 holo_map154
    holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 17 60 65 162 2 26 7 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query2161 ordered_query4085 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0735 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 60 17 65 56 3 3 6 18 1
    (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2204 ordered_query1204 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 17 60 32 56 3 12 10 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4372
    ordered_query4052 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 60 17 32 162 2 16 23
    28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4415 ordered_query1171 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0471
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1681_1092 :
    rowColumnCheck integerGrams directData pair1681 1092 = true :=
  row_decoded_column integerGrams directData pair1681 pair1092 1092 pair_query1092.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1681 pair1092 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1681 pair1092 32 65 18 57 0 0 0 0 0 pair_query1681.permutations pair_query1092.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1681 pair1092 1681 1092 154 3 6 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1681 pair_query1092 holo_map154 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 18
    57 65 34 1 32 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2162 ordered_query3884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1289 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 57 18 65 184 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2201 ordered_query1271 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 18 57 32 184 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4373 ordered_query3851
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 57 18 32 34 1 19 22 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query4412 ordered_query1238 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0782 (by decide +kernel) )) scalar065_10)

theorem coefficient_1681_1141 :
    rowColumnCheck integerGrams directData pair1681 1141 = true :=
  row_decoded_column integerGrams directData pair1681 pair1141 1141 pair_query1141.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1681 pair1141 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1681 pair1141 32 65 19 58 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1681.permutations
    pair_query1141.permutations (row_hnum_of_cached_queries integerGrams directData pair1681 pair1141 1681 1141 154 3 6 4 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1681
    pair_query1141 holo_map154 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 19 58 65 42 2 26 7 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2163 ordered_query3951 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0735 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    58 19 65 176 3 3 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2202 ordered_query1338 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 19 58 32 176 3 12 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4374 ordered_query3918 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 58 19 32 42 2 16 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4413 ordered_query1305 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0471 (by decide +kernel) )) scalar056_02)

theorem coefficient_1681_1416 :
    rowColumnCheck integerGrams directData pair1681 1416 = true :=
  row_decoded_column integerGrams directData pair1681 pair1416 1416 pair_query1416.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1681 pair1416 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1681
    pair1416 32 65 25 66 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1681.permutations pair_query1416.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1681 pair1416 1681 1416 154 3 6 5 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1681 pair_query1416 holo_map154
    holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 25 66 65 2 1 32 39 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query2169 ordered_query4487 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 66
    25 65 152 2 7 6 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2210 ordered_query1740 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 25 66 32 152 2 15 16 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query4380 ordered_query4454 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0436 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 66 25 32 2 1 29 22 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4421 ordered_query1707 First066Data.first066_mixed_map002
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1182 (by decide +kernel) )) scalar036_01)

theorem coefficient_1681_1681 :
    rowColumnCheck integerGrams directData pair1681 1681 = true :=
  row_decoded_column integerGrams directData pair1681 pair1681 1681 pair_query1681.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1681 pair1681 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1681
    pair1681 32 65 32 65 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1681.permutations pair_query1681.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1681 pair1681 1681 1681 154 3 6 6 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1681 pair_query1681 holo_map154
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 32 65 65 0 0 32 65 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2176 ordered_query4420 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 65
    32 65 154 3 6 6 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2209 ordered_query2209 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 32 65 32 154 3 12 12 18 1 1 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query4387 ordered_query4387 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 65 32 32 0 0 65 32 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4420 ordered_query2176 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4387 (by decide +kernel) )) scalar056_13)

theorem coefficient_1681_1887 :
    rowColumnCheck integerGrams directData pair1681 1887 = true :=
  row_decoded_column integerGrams directData pair1681 pair1887 1887 pair_query1887.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1681 pair1887 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1681 pair1887 32 65 39 54 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1681.permutations
    pair_query1887.permutations (row_hnum_of_cached_queries integerGrams directData pair1681 pair1887 1681 1887 154 3 6 8 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1681
    pair_query1887 holo_map154 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 39 54 65 33 2 3 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2183 ordered_query3683 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0107 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 32 54 39 65 187 3 6 14 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2198 ordered_query2678 mixed_map187 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 39 54 32 187 3 17 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4394 ordered_query3650 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65
    54 39 32 33 2 26 12 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4409 ordered_query2645 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0740 (by decide +kernel) )) scalar056_02)

theorem coefficient_1681_2007 :
    rowColumnCheck integerGrams directData pair1681 2007 = true :=
  row_decoded_column integerGrams directData pair1681 pair2007 2007 pair_query2007.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1681 pair2007 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1681
    pair2007 32 65 44 49 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1681.permutations pair_query2007.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1681 pair2007 1681 2007 154 3 6 7 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1681 pair_query2007 holo_map154
    holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 44 49 65 171 3 6 14 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query2188 ordered_query3348 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 49 44 65 49 2 3 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2193 ordered_query3013 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 44 49 32 49 2 26 12 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4399
    ordered_query3315 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 49 44 32 171 3 17 12
    18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4404 ordered_query2980 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1682_0059 :
    rowColumnCheck integerGrams directData pair1682 59 = true :=
  row_decoded_column integerGrams directData pair1682 pair0059 59 pair_query0059.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1682 pair0059 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1682 pair0059 32 66 0 59 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query1682.permutations
    pair_query0059.permutations (row_hnum_of_cached_queries integerGrams directData pair1682 pair0059 1682 59 152 2 7 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query1682
    pair_query0059 holo_map152 holo_dim2 holo_nums2 entry_holo2_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 0 59 66 168 2 17 7 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2144 ordered_query4019 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0483 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 32 59 0 66 48 2 3 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2203 ordered_query0066 First066Data.first066_mixed_map048
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 0 59 32 48 2 17 12 28 1 1 (-3077298693035345688689974194)
    (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query4422 ordered_query3985 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 59 0 32 168 2 16 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query4481 ordered_query0032
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0448 (by decide +kernel) )) scalar063_04)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
