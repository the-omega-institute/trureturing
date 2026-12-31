/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First030/ColumnBatches/Batch006
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First030/ColumnBatches/Batch006.coefficient_1605_1455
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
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

theorem coefficient_1605_1455 :
    rowColumnCheck integerGrams directData pair1605 1455 = true :=
  row_decoded_column integerGrams directData pair1605 pair1455 1455 pair_query1455.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1605 pair1455 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1605 pair1455 30 60 26 64 0 0 0 0 0 pair_query1605.permutations pair_query1455.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1605 pair1455 1605 1455 176 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1605 pair_query1455 holo_map176 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    26 64 60 130 2 24 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2036 ordered_query4348 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0688 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 64 26 60 50 2 9 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2074 ordered_query1802 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 26 64 30 50 2 13 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4046 ordered_query4318
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 64 26 30 130 2 7 21 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4084 ordered_query1772 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_1605_1605 :
    rowColumnCheck integerGrams directData pair1605 1605 = true :=
  row_decoded_column integerGrams directData pair1605 pair1605 1605 pair_query1605.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1605 pair1605 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1605 pair1605 30 60 30 60 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query1605.permutations
    pair_query1605.permutations (row_hnum_of_cached_queries integerGrams directData pair1605 pair1605 1605 1605 176 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query1605
    pair_query1605 holo_map176 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 30 60 60 0 0 30 60 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query2040 ordered_query4080 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2070 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 60 30 60 176 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query2070 ordered_query2070 First066Data.first066_mixed_map176
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 30 60 30 176 3 8 8 18 1 1 64675141289472036797976301800
    64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query4050 ordered_query4050 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 60 60 30 30 0 0 60 30 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4080 ordered_query2040
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4050 (by decide +kernel) )) scalar030_06)

theorem coefficient_1605_1640 :
    rowColumnCheck integerGrams directData pair1605 1640 = true :=
  row_decoded_column integerGrams directData pair1605 pair1640 1640 pair_query1640.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1605 pair1640 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1605 pair1640 30 60 31 59 0 0 0 0 0 pair_query1605.permutations pair_query1640.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1605 pair1640 1605 1640 176 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1605 pair_query1640 holo_map176 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    31 59 60 8 1 6 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2041 ordered_query4013 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0269 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 59 31 60 184 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2069 ordered_query2137 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 31 59 30 184 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4051 ordered_query3983
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 59 31 30 8 1 39 16 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4079 ordered_query2107 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1576 (by decide +kernel) )) scalar065_10)

theorem coefficient_1605_1674 :
    rowColumnCheck integerGrams directData pair1605 1674 = true :=
  row_decoded_column integerGrams directData pair1605 pair1674 1674 pair_query1674.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1605 pair1674 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1605 pair1674 30 60 32 58 0 0 0 0 0 pair_query1605.permutations pair_query1674.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1605 pair1674 1605 1674 176 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1605 pair_query1674 holo_map176 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    32 58 60 136 1 6 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2042 ordered_query3946 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0269 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 58 32 60 56 3 1 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2068 ordered_query2204 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 32 58 30 56 3 10 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4052 ordered_query3916
    First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 58 32 30 136 1 39 16 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4078 ordered_query2174 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1576 (by decide +kernel) )) scalar065_10)

theorem coefficient_1605_1707 :
    rowColumnCheck integerGrams directData pair1605 1707 = true :=
  row_decoded_column integerGrams directData pair1605 pair1707 1707 pair_query1707.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1605 pair1707 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1605
    pair1707 30 60 33 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query1605.permutations pair_query1707.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1605 pair1707 1605 1707 176 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1605 pair_query1707 holo_map176
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 33 57 60 128 1 6 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query2043 ordered_query3879 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 57 33 60 48 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2067 ordered_query2271 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 33 57 30 48 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4053
    ordered_query3849 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 57 33 30 128 1 19 16
    40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4077 ordered_query2241 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0776
    (by decide +kernel) )) scalar030_03)

theorem coefficient_1605_1916 :
    rowColumnCheck integerGrams directData pair1605 1916 = true :=
  row_decoded_column integerGrams directData pair1605 pair1916 1916 pair_query1916.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1605 pair1916 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1605 pair1916 30 60 40 56 0 0 0 0 0 pair_query1605.permutations pair_query1916.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1605 pair1916 1605 1916 176 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1605 pair_query1916 holo_map176 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    40 56 60 161 3 1 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2050 ordered_query3812 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0033 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 56 40 60 17 1 9 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2066 ordered_query2740 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 40 56 30 17 1 33 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4060 ordered_query3782
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1339 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 56 40 30 161 3 16 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4076 ordered_query2710 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) )) scalar065_10)

theorem coefficient_1605_2051 :
    rowColumnCheck integerGrams directData pair1605 2051 = true :=
  row_decoded_column integerGrams directData pair1605 pair2051 2051 pair_query2051.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1605 pair2051 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1605 pair2051 30 60 46 50 0 0 0 0 0 pair_query1605.permutations pair_query2051.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1605 pair2051 1605 2051 176 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1605 pair_query2051 holo_map176 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    46 50 60 1 1 9 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2056 ordered_query3410 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0383 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 50 46 60 177 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2060 ordered_query3142 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 46 50 30 177 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4066 ordered_query3380
    First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 50 46 30 1 1 33 19 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4070 ordered_query3112 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1339 (by decide +kernel) )) scalar065_10)

theorem coefficient_1606_0324 :
    rowColumnCheck integerGrams directData pair1606 324 = true :=
  row_decoded_column integerGrams directData pair1606 pair0324 324 pair_query0324.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1606 pair0324 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1606
    pair0324 30 61 4 66 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query1606.permutations pair_query0324.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1606 pair0324 1606 324 52 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1606 pair_query0324 holo_map052
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 4 66 61 36 2 10 16 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query2014 ordered_query4483 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 66
    4 61 16 1 9 4 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2076 ordered_query0329 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0364 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 4 66 30 16 1 14 19 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950)
    IntegerQuarticData.mixed1 ordered_query4091 ordered_query4452 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0579 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 66 4 30 36 2 7 1 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4153 ordered_query0298 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0197 (by decide +kernel) )) scalar030_04)

theorem coefficient_1606_1195 :
    rowColumnCheck integerGrams directData pair1606 1195 = true :=
  row_decoded_column integerGrams directData pair1606 pair1195 1195 pair_query1195.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1606 pair1195 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1606 pair1195 30 61 20 65 0 0 0 0 0 pair_query1606.permutations pair_query1195.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1606 pair1195 1606 1195 52 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1606 pair_query1195 holo_map052 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    20 65 61 38 2 24 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2030 ordered_query4416 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0688 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 65 20 61 18 2 9 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2075 ordered_query1401 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 20 65 30 18 2 14 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4107 ordered_query4385
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 65 20 30 38 2 7 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4152 ordered_query1370 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_1606_1495 :
    rowColumnCheck integerGrams directData pair1606 1495 = true :=
  row_decoded_column integerGrams directData pair1606 pair1495 1495 pair_query1495.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1606 pair1495 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1606 pair1495 30 61 27 64 0 0 0 0 0 pair_query1606.permutations pair_query1495.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1606 pair1495 1606 1495 52 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1606 pair_query1495 holo_map052 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    27 64 61 6 2 24 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2037 ordered_query4349 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0688 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 64 27 61 50 2 9 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2074 ordered_query1870 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 27 64 30 50 2 14 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4114 ordered_query4318
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 64 27 30 6 2 7 21 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4151 ordered_query1839 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_1606_1606 :
    rowColumnCheck integerGrams directData pair1606 1606 = true :=
  row_decoded_column integerGrams directData pair1606 pair1606 1606 pair_query1606.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1606 pair1606 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1606 pair1606 30 61 30 61 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query1606.permutations
    pair_query1606.permutations (row_hnum_of_cached_queries integerGrams directData pair1606 pair1606 1606 1606 52 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query1606
    pair_query1606 holo_map052 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 30 61 61 0 0 30 61 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query2040 ordered_query4148 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2071 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 61 30 61 52 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query2071 ordered_query2071 First066Data.first066_mixed_map052
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 30 61 30 52 3 8 8 18 1 1 64675141289472036797976301800
    64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query4117 ordered_query4117 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 61 61 30 30 0 0 61 30 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4148 ordered_query2040
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4117 (by decide +kernel) )) scalar030_06)

theorem coefficient_1606_1740 :
    rowColumnCheck integerGrams directData pair1606 1740 = true :=
  row_decoded_column integerGrams directData pair1606 pair1740 1740 pair_query1740.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1606 pair1740 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1606
    pair1740 30 61 34 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query1606.permutations pair_query1740.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1606 pair1740 1606 1740 52 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1606 pair_query1740 holo_map052
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 34 57 61 4 1 6 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query2044 ordered_query3880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 57 34 61 48 2 1 5 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2067 ordered_query2339 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 34 57 30 48 2 14 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4121
    ordered_query3849 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 57 34 30 4 1 19 16 40
    1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4144 ordered_query2308 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0776
    (by decide +kernel) )) scalar030_03)

theorem coefficient_1606_1778 :
    rowColumnCheck integerGrams directData pair1606 1778 = true :=
  row_decoded_column integerGrams directData pair1606 pair1778 1778 pair_query1778.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1606 pair1778 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1606 pair1778 30 61 35 63 0 0 0 0 0 pair_query1606.permutations pair_query1778.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1606 pair1778 1606 1778 52 3 1 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1606 pair_query1778 holo_map052 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 35
    63 61 68 1 6 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2045 ordered_query4282 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 63 35 61 112 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2073 ordered_query2406 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 35 63 30 112 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4122 ordered_query4251
    First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 63 35 30 68 1 29 16 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4150 ordered_query2375 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1176 (by decide +kernel) )) scalar065_10)

theorem coefficient_1606_1808 :
    rowColumnCheck integerGrams directData pair1606 1808 = true :=
  row_decoded_column integerGrams directData pair1606 pair1808 1808 pair_query1808.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1606 pair1808 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1606 pair1808 30 61 36 62 0 0 0 0 0 pair_query1606.permutations pair_query1808.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1606 pair1808 1606 1808 52 3 1 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1606 pair_query1808 holo_map052 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 36
    62 61 64 1 6 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2046 ordered_query4215 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0269 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 62 36 61 116 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2072 ordered_query2473 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 36 62 30 116 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4123 ordered_query4184
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 62 36 30 64 1 39 16 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4149 ordered_query2442 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1576 (by decide +kernel) )) scalar065_10)

theorem coefficient_1606_1942 :
    rowColumnCheck integerGrams directData pair1606 1942 = true :=
  row_decoded_column integerGrams directData pair1606 pair1942 1942 pair_query1942.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1606 pair1942 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1606 pair1942 30 61 41 56 0 0 0 0 0 pair_query1606.permutations pair_query1942.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1606 pair1942 1606 1942 52 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1606 pair_query1942 holo_map052 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    41 56 61 37 3 1 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2051 ordered_query3813 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0033 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 56 41 61 17 1 9 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2066 ordered_query2808 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0384 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 41 56 30 17 1 34 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4128 ordered_query3782
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1379 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 56 41 30 37 3 16 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4143 ordered_query2777 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) )) scalar065_10)

theorem coefficient_1606_2052 :
    rowColumnCheck integerGrams directData pair1606 2052 = true :=
  row_decoded_column integerGrams directData pair1606 pair2052 2052 pair_query2052.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1606 pair2052 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1606 pair2052 30 61 46 51 0 0 0 0 0 pair_query1606.permutations pair_query2052.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1606 pair2052 1606 2052 52 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1606 pair_query2052 holo_map052 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    46 51 61 1 1 9 24 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2056 ordered_query3478 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0384 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 51 46 61 53 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2061 ordered_query3143 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 46 51 30 53 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4133 ordered_query3447
    First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 51 46 30 1 1 34 19 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4138 ordered_query3112 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1379 (by decide +kernel) )) scalar065_10)

theorem coefficient_1607_0566 :
    rowColumnCheck integerGrams directData pair1607 566 = true :=
  row_decoded_column integerGrams directData pair1607 pair0566 566 pair_query0566.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1607 pair0566 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1607
    pair0566 30 62 8 66 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query1607.permutations pair_query0566.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1607 pair0566 1607 566 116 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1607 pair_query0566 holo_map116
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 8 66 62 100 2 10 16 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query2018 ordered_query4484 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 66
    8 62 16 1 9 5 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2076 ordered_query0598 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0365 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 8 66 30 16 1 15 19 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950)
    IntegerQuarticData.mixed1 ordered_query4162 ordered_query4452 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0619 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 62 66 8 30 100 2 7 1 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4220 ordered_query0566 First066Data.first066_mixed_map100
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0197 (by decide +kernel) )) scalar030_04)

theorem coefficient_1607_1241 :
    rowColumnCheck integerGrams directData pair1607 1241 = true :=
  row_decoded_column integerGrams directData pair1607 pair1241 1241 pair_query1241.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1607 pair1241 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1607 pair1241 30 62 21 65 0 0 0 0 0 pair_query1607.permutations pair_query1241.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1607 pair1241 1607 1241 116 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1607 pair_query1241 holo_map116 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    21 65 62 102 2 24 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2031 ordered_query4417 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0688 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 65 21 62 18 2 9 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2075 ordered_query1469 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 21 65 30 18 2 15 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4175 ordered_query4385
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 65 21 30 102 2 7 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4219 ordered_query1437 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_1607_1534 :
    rowColumnCheck integerGrams directData pair1607 1534 = true :=
  row_decoded_column integerGrams directData pair1607 pair1534 1534 pair_query1534.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1607 pair1534 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1607 pair1534 30 62 28 64 0 0 0 0 0 pair_query1607.permutations pair_query1534.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1607 pair1534 1607 1534 116 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1607 pair_query1534 holo_map116 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    28 64 62 70 2 24 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2038 ordered_query4350 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0688 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 64 28 62 50 2 9 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2074 ordered_query1938 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 28 64 30 50 2 15 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4182 ordered_query4318
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 64 28 30 70 2 7 21 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4218 ordered_query1906 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_1607_1607 :
    rowColumnCheck integerGrams directData pair1607 1607 = true :=
  row_decoded_column integerGrams directData pair1607 pair1607 1607 pair_query1607.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1607 pair1607 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1607 pair1607 30 62 30 62 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query1607.permutations
    pair_query1607.permutations (row_hnum_of_cached_queries integerGrams directData pair1607 pair1607 1607 1607 116 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query1607
    pair_query1607 holo_map116 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 30 62 62 0 0 30 62 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query2040 ordered_query4216 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2072 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 62 30 62 116 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query2072 ordered_query2072 First066Data.first066_mixed_map116
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 30 62 30 116 3 8 8 18 1 1 64675141289472036797976301800
    64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query4184 ordered_query4184 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 62 62 30 30 0 0 62 30 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4216 ordered_query2040
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4184 (by decide +kernel) )) scalar030_06)

theorem coefficient_1607_1746 :
    rowColumnCheck integerGrams directData pair1607 1746 = true :=
  row_decoded_column integerGrams directData pair1607 pair1746 1746 pair_query1746.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1607 pair1746 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1607 pair1746 30 62 34 63 0 0 0 0 0 pair_query1607.permutations pair_query1746.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1607 pair1746 1607 1746 116 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1607 pair_query1746 holo_map116 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    34 63 62 4 1 6 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2044 ordered_query4283 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 63 34 62 112 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2073 ordered_query2340 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 34 63 30 112 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4188 ordered_query4251
    First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 63 34 30 4 1 29 16 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4217 ordered_query2308 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1176 (by decide +kernel) )) scalar065_10)

theorem coefficient_1607_1772 :
    rowColumnCheck integerGrams directData pair1607 1772 = true :=
  row_decoded_column integerGrams directData pair1607 pair1772 1772 pair_query1772.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1607 pair1772 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1607
    pair1772 30 62 35 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query1607.permutations pair_query1772.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1607 pair1772 1607 1772 116 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1607 pair_query1772 holo_map116
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 35 57 62 68 1 6 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query2045 ordered_query3881 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 57 35 62 48 2 1 6 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2067 ordered_query2407 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 35 57 30 48 2 15 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4189
    ordered_query3849 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 57 35 30 68 1 19 16
    40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4211 ordered_query2375 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0776
    (by decide +kernel) )) scalar030_03)

theorem coefficient_1607_1807 :
    rowColumnCheck integerGrams directData pair1607 1807 = true :=
  row_decoded_column integerGrams directData pair1607 pair1807 1807 pair_query1807.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1607 pair1807 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1607 pair1807 30 62 36 61 0 0 0 0 0 pair_query1607.permutations pair_query1807.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1607 pair1807 1607 1807 116 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1607 pair_query1807 holo_map116 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    36 61 62 64 1 6 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2046 ordered_query4149 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 61 36 62 52 3 1 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2071 ordered_query2474 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 36 61 30 52 3 9 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4190 ordered_query4117
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 61 36 30 64 1 29 16 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4215 ordered_query2442 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1176 (by decide +kernel) )) scalar065_10)

theorem coefficient_1607_1967 :
    rowColumnCheck integerGrams directData pair1607 1967 = true :=
  row_decoded_column integerGrams directData pair1607 pair1967 1967 pair_query1967.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1607 pair1967 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1607 pair1967 30 62 42 56 0 0 0 0 0 pair_query1607.permutations pair_query1967.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1607 pair1967 1607 1967 116 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1607 pair_query1967 holo_map116 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    42 56 62 101 3 1 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2052 ordered_query3814 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0033 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 56 42 62 17 1 9 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2066 ordered_query2876 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0385 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 42 56 30 17 1 35 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4196 ordered_query3782
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1419 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 56 42 30 101 3 16 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4210 ordered_query2844 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) )) scalar065_10)

theorem coefficient_1607_2053 :
    rowColumnCheck integerGrams directData pair1607 2053 = true :=
  row_decoded_column integerGrams directData pair1607 pair2053 2053 pair_query2053.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1607 pair2053 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1607 pair2053 30 62 46 52 0 0 0 0 0 pair_query1607.permutations pair_query2053.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1607 pair2053 1607 2053 116 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1607 pair_query2053 holo_map116 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    46 52 62 1 1 9 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2056 ordered_query3546 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0385 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 52 46 62 117 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2062 ordered_query3144 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 46 52 30 117 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4200 ordered_query3514
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 52 46 30 1 1 35 19 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4206 ordered_query3112 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1419 (by decide +kernel) )) scalar065_10)

theorem coefficient_1608_0792 :
    rowColumnCheck integerGrams directData pair1608 792 = true :=
  row_decoded_column integerGrams directData pair1608 pair0792 792 pair_query0792.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1608 pair0792 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1608
    pair0792 30 63 12 66 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query1608.permutations pair_query0792.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1608 pair0792 1608 792 112 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1608 pair_query0792 holo_map112
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 12 66 63 96 2 10 16 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query2022 ordered_query4485 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 66
    12 63 16 1 9 6 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2076 ordered_query0867 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0366 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 12 66 30 16 1 16 19 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950)
    IntegerQuarticData.mixed1 ordered_query4233 ordered_query4452 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0659 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 63 66 12 30 96 2 7 1 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4287 ordered_query0834 First066Data.first066_mixed_map096
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0197 (by decide +kernel) )) scalar030_04)

theorem coefficient_1608_1286 :
    rowColumnCheck integerGrams directData pair1608 1286 = true :=
  row_decoded_column integerGrams directData pair1608 pair1286 1286 pair_query1286.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1608 pair1286 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1608 pair1286 30 63 22 65 0 0 0 0 0 pair_query1608.permutations pair_query1286.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1608 pair1286 1608 1286 112 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1608 pair_query1286 holo_map112 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    22 65 63 98 2 24 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2032 ordered_query4418 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0688 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 65 22 63 18 2 9 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2075 ordered_query1537 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 22 65 30 18 2 16 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4243 ordered_query4385
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 65 22 30 98 2 7 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4286 ordered_query1504 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_1608_1572 :
    rowColumnCheck integerGrams directData pair1608 1572 = true :=
  row_decoded_column integerGrams directData pair1608 pair1572 1572 pair_query1572.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1608 pair1572 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1608 pair1572 30 63 29 64 0 0 0 0 0 pair_query1608.permutations pair_query1572.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1608 pair1572 1608 1572 112 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1608 pair_query1572 holo_map112 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    29 64 63 66 2 24 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2039 ordered_query4351 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0688 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 64 29 63 50 2 9 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2074 ordered_query2006 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 29 64 30 50 2 16 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4250 ordered_query4318
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 64 29 30 66 2 7 21 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4285 ordered_query1973 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_1608_1608 :
    rowColumnCheck integerGrams directData pair1608 1608 = true :=
  row_decoded_column integerGrams directData pair1608 pair1608 1608 pair_query1608.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1608 pair1608 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1608 pair1608 30 63 30 63 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query1608.permutations
    pair_query1608.permutations (row_hnum_of_cached_queries integerGrams directData pair1608 pair1608 1608 1608 112 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query1608
    pair_query1608 holo_map112 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 30 63 63 0 0 30 63 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query2040 ordered_query4284 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2073 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 63 30 63 112 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query2073 ordered_query2073 First066Data.first066_mixed_map112
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 30 63 30 112 3 8 8 18 1 1 64675141289472036797976301800
    64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query4251 ordered_query4251 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 63 63 30 30 0 0 63 30 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4284 ordered_query2040
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4251 (by decide +kernel) )) scalar030_06)

theorem coefficient_1608_1745 :
    rowColumnCheck integerGrams directData pair1608 1745 = true :=
  row_decoded_column integerGrams directData pair1608 pair1745 1745 pair_query1745.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1608 pair1745 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1608 pair1745 30 63 34 62 0 0 0 0 0 pair_query1608.permutations pair_query1745.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1608 pair1745 1608 1745 112 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1608 pair_query1745 holo_map112 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    34 62 63 4 1 6 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2044 ordered_query4217 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0269 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 62 34 63 116 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2072 ordered_query2341 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 34 62 30 116 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4255 ordered_query4184
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 62 34 30 4 1 39 16 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4283 ordered_query2308 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1576 (by decide +kernel) )) scalar065_10)

theorem coefficient_1608_1776 :
    rowColumnCheck integerGrams directData pair1608 1776 = true :=
  row_decoded_column integerGrams directData pair1608 pair1776 1776 pair_query1776.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1608 pair1776 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1608 pair1776 30 63 35 61 0 0 0 0 0 pair_query1608.permutations pair_query1776.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1608 pair1776 1608 1776 112 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1608 pair_query1776 holo_map112 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    35 61 63 68 1 6 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2045 ordered_query4150 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0269 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 61 35 63 52 3 1 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2071 ordered_query2408 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 35 61 30 52 3 10 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4256 ordered_query4117
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 61 35 30 68 1 39 16 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4282 ordered_query2375 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1576 (by decide +kernel) )) scalar065_10)

theorem coefficient_1608_1803 :
    rowColumnCheck integerGrams directData pair1608 1803 = true :=
  row_decoded_column integerGrams directData pair1608 pair1803 1803 pair_query1803.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1608 pair1803 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1608
    pair1803 30 63 36 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query1608.permutations pair_query1803.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1608 pair1803 1608 1803 112 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1608 pair_query1803 holo_map112
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 36 57 63 64 1 6 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query2046 ordered_query3882 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 57 36 63 48 2 1 7 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2067 ordered_query2475 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 36 57 30 48 2 16 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4257
    ordered_query3849 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 57 36 30 64 1 19 16
    40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4278 ordered_query2442 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0776
    (by decide +kernel) )) scalar030_03)

theorem coefficient_1608_1991 :
    rowColumnCheck integerGrams directData pair1608 1991 = true :=
  row_decoded_column integerGrams directData pair1608 pair1991 1991 pair_query1991.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1608 pair1991 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1608 pair1991 30 63 43 56 0 0 0 0 0 pair_query1608.permutations pair_query1991.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1608 pair1991 1608 1991 112 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1608 pair_query1991 holo_map112 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    43 56 63 97 3 1 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2053 ordered_query3815 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0033 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 56 43 63 17 1 9 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2066 ordered_query2944 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0386 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 43 56 30 17 1 36 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4264 ordered_query3782
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1459 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 56 43 30 97 3 16 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4277 ordered_query2911 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) )) scalar065_10)

theorem coefficient_1608_2054 :
    rowColumnCheck integerGrams directData pair1608 2054 = true :=
  row_decoded_column integerGrams directData pair1608 pair2054 2054 pair_query2054.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1608 pair2054 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1608 pair2054 30 63 46 53 0 0 0 0 0 pair_query1608.permutations pair_query2054.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1608 pair2054 1608 2054 112 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1608 pair_query2054 holo_map112 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    46 53 63 1 1 9 26 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2056 ordered_query3614 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0386 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 53 46 63 113 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2063 ordered_query3145 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 46 53 30 113 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4267 ordered_query3581
    First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 53 46 30 1 1 36 19 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4274 ordered_query3112 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1459 (by decide +kernel) )) scalar065_10)

theorem coefficient_1609_0065 :
    rowColumnCheck integerGrams directData pair1609 65 = true :=
  row_decoded_column integerGrams directData pair1609 pair0065 65 pair_query0065.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1609 pair0065 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1609 pair0065 30 64 0 65 0 0 0 0 0 pair_query1609.permutations pair_query0065.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1609 pair0065 1609 65 50 2 9 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1609 pair_query0065 holo_map050 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 0
    65 64 32 1 10 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2010 ordered_query4419 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0429 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 65 0 64 18 2 9 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2075 ordered_query0064 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 0 65 30 18 2 17 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4288 ordered_query4385
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 65 0 30 32 1 39 0 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4353 ordered_query0030 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1560 (by decide +kernel) )) scalar065_10)

theorem coefficient_1609_1002 :
    rowColumnCheck integerGrams directData pair1609 1002 = true :=
  row_decoded_column integerGrams directData pair1609 pair1002 1002 pair_query1002.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1609 pair1002 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1609 pair1002 30 64 16 66 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query1609.permutations
    pair_query1002.permutations (row_hnum_of_cached_queries integerGrams directData pair1609 pair1002 1609 1002 50 2 9 8 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query1609 pair_query1002 holo_map050 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 16 66 64 34 1 30 39 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2026 ordered_query4486 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 66 16 64 16 1 9 7 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query2076 ordered_query1136 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0367 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 16 66 30 16 1 17 19 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query4304 ordered_query4452 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0699 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 66 16 30 34 1 29 20 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query4354 ordered_query1102
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1180 (by decide +kernel) )) scalar030_02)

theorem coefficient_1609_1322 :
    rowColumnCheck integerGrams directData pair1609 1322 = true :=
  row_decoded_column integerGrams directData pair1609 pair1322 1322 pair_query1322.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1609 pair1322 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1609 pair1322 30 64 23 57 0 0 0 0 0 pair_query1609.permutations pair_query1322.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1609 pair1322 1609 1322 50 2 9 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1609 pair_query1322 holo_map050 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    23 57 64 2 1 30 9 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2033 ordered_query3883 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1209 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 57 23 64 48 2 1 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2067 ordered_query1605 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 23 57 30 48 2 19 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4311 ordered_query3849
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 57 23 30 2 1 19 20 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4345 ordered_query1571 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0780 (by decide +kernel) )) scalar065_10)

theorem coefficient_1609_1366 :
    rowColumnCheck integerGrams directData pair1609 1366 = true :=
  row_decoded_column integerGrams directData pair1609 pair1366 1366 pair_query1366.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1609 pair1366 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1609 pair1366 30 64 24 58 0 0 0 0 0 pair_query1609.permutations pair_query1366.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1609 pair1366 1609 1366 50 2 9 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1609 pair_query1366 holo_map050 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    24 58 64 10 2 24 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2034 ordered_query3950 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0679 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 58 24 64 56 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2068 ordered_query1672 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 24 58 30 56 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4312 ordered_query3916
    First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 58 24 30 10 2 16 21 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4346 ordered_query1638 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0469 (by decide +kernel) )) scalar065_10)

theorem coefficient_1609_1409 :
    rowColumnCheck integerGrams directData pair1609 1409 = true :=
  row_decoded_column integerGrams directData pair1609 pair1409 1409 pair_query1409.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1609 pair1409 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1609 pair1409 30 64 25 59 0 0 0 0 0 pair_query1609.permutations pair_query1409.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1609 pair1409 1609 1409 50 2 9 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1609 pair_query1409 holo_map050 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    25 59 64 138 2 24 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2035 ordered_query4017 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0679 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 59 25 64 184 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2069 ordered_query1739 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 25 59 30 184 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4313 ordered_query3983
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 59 25 30 138 2 16 21 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4347 ordered_query1705 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0469 (by decide +kernel) )) scalar065_10)

theorem coefficient_1609_1451 :
    rowColumnCheck integerGrams directData pair1609 1451 = true :=
  row_decoded_column integerGrams directData pair1609 pair1451 1451 pair_query1451.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1609 pair1451 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1609 pair1451 30 64 26 60 0 0 0 0 0 pair_query1609.permutations pair_query1451.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1609 pair1451 1609 1451 50 2 9 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1609 pair_query1451 holo_map050 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    26 60 64 130 2 24 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2036 ordered_query4084 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0679 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 60 26 64 176 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2070 ordered_query1806 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 26 60 30 176 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4314 ordered_query4050
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 60 26 30 130 2 16 21 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4348 ordered_query1772 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0469 (by decide +kernel) )) scalar065_10)

theorem coefficient_1609_1492 :
    rowColumnCheck integerGrams directData pair1609 1492 = true :=
  row_decoded_column integerGrams directData pair1609 pair1492 1492 pair_query1492.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1609 pair1492 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1609 pair1492 30 64 27 61 0 0 0 0 0 pair_query1609.permutations pair_query1492.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1609 pair1492 1609 1492 50 2 9 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1609 pair_query1492 holo_map050 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    27 61 64 6 2 24 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2037 ordered_query4151 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0679 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 61 27 64 52 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2071 ordered_query1873 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 27 61 30 52 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4315 ordered_query4117
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 61 27 30 6 2 16 21 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4349 ordered_query1839 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0469 (by decide +kernel) )) scalar065_10)

theorem coefficient_1609_1532 :
    rowColumnCheck integerGrams directData pair1609 1532 = true :=
  row_decoded_column integerGrams directData pair1609 pair1532 1532 pair_query1532.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1609 pair1532 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1609 pair1532 30 64 28 62 0 0 0 0 0 pair_query1609.permutations pair_query1532.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1609 pair1532 1609 1532 50 2 9 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1609 pair_query1532 holo_map050 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    28 62 64 70 2 24 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2038 ordered_query4218 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0679 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 62 28 64 116 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2072 ordered_query1940 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 28 62 30 116 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4316 ordered_query4184
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 62 28 30 70 2 16 21 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4350 ordered_query1906 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0469 (by decide +kernel) )) scalar065_10)

theorem coefficient_1609_1571 :
    rowColumnCheck integerGrams directData pair1609 1571 = true :=
  row_decoded_column integerGrams directData pair1609 pair1571 1571 pair_query1571.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1609 pair1571 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1609 pair1571 30 64 29 63 0 0 0 0 0 pair_query1609.permutations pair_query1571.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1609 pair1571 1609 1571 50 2 9 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1609 pair_query1571 holo_map050 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    29 63 64 66 2 24 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2039 ordered_query4285 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0679 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 63 29 64 112 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2073 ordered_query2007 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 29 63 30 112 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4317 ordered_query4251
    First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 63 29 30 66 2 16 21 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4351 ordered_query1973 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0469 (by decide +kernel) )) scalar065_10)

theorem coefficient_1609_1609 :
    rowColumnCheck integerGrams directData pair1609 1609 = true :=
  row_decoded_column integerGrams directData pair1609 pair1609 1609 pair_query1609.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1609 pair1609 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1609 pair1609 30 64 30 64 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query1609.permutations
    pair_query1609.permutations (row_hnum_of_cached_queries integerGrams directData pair1609 pair1609 1609 1609 50 2 9 9 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query1609
    pair_query1609 holo_map050 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 30 64 64 0 0 30 64 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query2040 ordered_query4352 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2074 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 64 30 64 50 2 9 9 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query2074 ordered_query2074 First066Data.first066_mixed_map050
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 30 64 30 50 2 18 18 28 (-1) (-1) 63741653052967504025033587965
    63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query4318 ordered_query4318 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 64 30 30 0 0 64 30 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query4352 ordered_query2040
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4318 (by decide +kernel) )) scalar047_03)

theorem coefficient_1609_1831 :
    rowColumnCheck integerGrams directData pair1609 1831 = true :=
  row_decoded_column integerGrams directData pair1609 pair1831 1831 pair_query1831.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1609 pair1831 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1609
    pair1831 30 64 37 55 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query1609.permutations pair_query1831.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1609 pair1831 1609 1831 50 2 9 11 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query1609 pair_query1831
    holo_map050 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 37 55 64 33 2 1 22 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730
    IntegerQuarticData.mixed2 ordered_query2047 ordered_query3749 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 55 37 64 19 2 9 20 28 1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query2065 ordered_query2543 First066Data.first066_mixed_map019
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 37 55 30 19 2 25 18 28 (-1) 1 (-34242231940427512342629963675)
    34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query4325 ordered_query3715 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 55 37 30 33 2 27 10 28 (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query4343 ordered_query2509
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0766 (by decide +kernel) )) scalar047_01)

theorem coefficient_1609_2014 :
    rowColumnCheck integerGrams directData pair1609 2014 = true :=
  row_decoded_column integerGrams directData pair1609 pair2014 2014 pair_query2014.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1609 pair2014 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1609 pair2014 30 64 44 56 0 0 0 0 0 pair_query1609.permutations pair_query2014.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1609 pair2014 1609 2014 50 2 9 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1609 pair_query2014 holo_map050 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 44 56 64 35 2 9 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2054 ordered_query3816 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0275
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 56 44 64 17 1 9 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2066 ordered_query3012 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0387 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 44 56 30 17 1 37 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1
    ordered_query4332 ordered_query3782 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1499 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 56
    44 30 35 2 26 18 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4344 ordered_query2978 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel)
    )) scalar065_10)

theorem coefficient_1609_2027 :
    rowColumnCheck integerGrams directData pair1609 2027 = true :=
  row_decoded_column integerGrams directData pair1609 pair2027 2027 pair_query2027.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1609 pair2027 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1609 pair2027 30 64 45 47 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query1609.permutations
    pair_query2027.permutations (row_hnum_of_cached_queries integerGrams directData pair1609 pair2027 1609 2027 50 2 9 10 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query1609
    pair_query2027 holo_map050 holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 45 47 64 3 2 9 20 28 1 1 (-34243527198477718498674462165) (-34243527198477718498674462165)
    IntegerQuarticData.mixed2 ordered_query2055 ordered_query3213 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 47 45 64 49 2 1 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query2057 ordered_query3079 First066Data.first066_mixed_map049
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 45 47 30 49 2 27 10 28 1 1 (-8754044484232528676503037730)
    (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query4333 ordered_query3179 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0766 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 47 45 30 3 2 25 18 28 1 1 (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query4335 ordered_query3045
    First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718 (by decide +kernel) )) scalar030_00)

theorem coefficient_1609_2055 :
    rowColumnCheck integerGrams directData pair1609 2055 = true :=
  row_decoded_column integerGrams directData pair1609 pair2055 2055 pair_query2055.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1609 pair2055 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1609 pair2055 30 64 46 54 0 0 0 0 0 pair_query1609.permutations pair_query2055.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1609 pair2055 1609 2055 50 2 9 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1609 pair_query2055 holo_map050 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 46 54 64 1 1 9 27 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2056 ordered_query3682 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0387 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 54 46 64 51 2 9 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2064 ordered_query3146 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 46 54 30 51 2 26 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4334 ordered_query3648
    First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 54 46 30 1 1 37 19 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4342 ordered_query3112 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1499 (by decide +kernel) )) scalar065_10)

theorem coefficient_1610_0064 :
    rowColumnCheck integerGrams directData pair1610 64 = true :=
  row_decoded_column integerGrams directData pair1610 pair0064 64 pair_query0064.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1610 pair0064 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1610 pair0064 30 65 0 64 0 0 0 0 0 pair_query1610.permutations pair_query0064.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1610 pair0064 1610 64 18 2 9 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1610 pair_query0064 holo_map018 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 0 64
    65 32 1 10 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2010 ordered_query4353 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0439 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 64 0 65 50 2 9 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2074 ordered_query0065 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 0 64 30 50 2 17 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4355 ordered_query4318
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 64 0 30 32 1 29 0 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4419 ordered_query0030 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1160 (by decide +kernel) )) scalar065_10)

theorem coefficient_1610_0993 :
    rowColumnCheck integerGrams directData pair1610 993 = true :=
  row_decoded_column integerGrams directData pair1610 pair0993 993 pair_query0993.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1610 pair0993 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1610 pair0993 30 65 16 57 0 0 0 0 0 pair_query1610.permutations pair_query0993.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1610 pair0993 1610 993 18 2 9 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1610 pair_query0993 holo_map018 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 16
    57 65 34 1 30 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2026 ordered_query3884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1209 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 57 16 65 48 2 1 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2067 ordered_query1137 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 16 57 30 48 2 18 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4371 ordered_query3849
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 57 16 30 34 1 19 20 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query4412 ordered_query1102 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0780 (by decide +kernel) )) scalar065_10)

theorem coefficient_1610_1044 :
    rowColumnCheck integerGrams directData pair1610 1044 = true :=
  row_decoded_column integerGrams directData pair1610 pair1044 1044 pair_query1044.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1610 pair1044 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1610 pair1044 30 65 17 58 0 0 0 0 0 pair_query1610.permutations pair_query1044.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1610 pair1044 1610 1044 18 2 9 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1610 pair_query1044 holo_map018 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 17
    58 65 42 2 24 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2027 ordered_query3951 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0679 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 58 17 65 56 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2068 ordered_query1204 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 17 58 30 56 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4372 ordered_query3916
    First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 58 17 30 42 2 16 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4413 ordered_query1169 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0469 (by decide +kernel) )) scalar065_10)

theorem coefficient_1610_1094 :
    rowColumnCheck integerGrams directData pair1610 1094 = true :=
  row_decoded_column integerGrams directData pair1610 pair1094 1094 pair_query1094.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1610 pair1094 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1610 pair1094 30 65 18 59 0 0 0 0 0 pair_query1610.permutations pair_query1094.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1610 pair1094 1610 1094 18 2 9 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1610 pair_query1094 holo_map018 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 18
    59 65 170 2 24 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2028 ordered_query4018 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0679 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 59 18 65 184 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2069 ordered_query1271 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 18 59 30 184 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4373 ordered_query3983
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 59 18 30 170 2 16 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4414 ordered_query1236 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0469 (by decide +kernel) )) scalar065_10)

theorem coefficient_1610_1143 :
    rowColumnCheck integerGrams directData pair1610 1143 = true :=
  row_decoded_column integerGrams directData pair1610 pair1143 1143 pair_query1143.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1610 pair1143 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1610 pair1143 30 65 19 60 0 0 0 0 0 pair_query1610.permutations pair_query1143.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1610 pair1143 1610 1143 18 2 9 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1610 pair_query1143 holo_map018 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 19
    60 65 162 2 24 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2029 ordered_query4085 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0679 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 60 19 65 176 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2070 ordered_query1338 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 19 60 30 176 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4374 ordered_query4050
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 60 19 30 162 2 16 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4415 ordered_query1303 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0469 (by decide +kernel) )) scalar065_10)

theorem coefficient_1610_1191 :
    rowColumnCheck integerGrams directData pair1610 1191 = true :=
  row_decoded_column integerGrams directData pair1610 pair1191 1191 pair_query1191.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1610 pair1191 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1610 pair1191 30 65 20 61 0 0 0 0 0 pair_query1610.permutations pair_query1191.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1610 pair1191 1610 1191 18 2 9 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1610 pair_query1191 holo_map018 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 20
    61 65 38 2 24 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2030 ordered_query4152 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0679 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 61 20 65 52 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2071 ordered_query1405 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 20 61 30 52 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4375 ordered_query4117
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 61 20 30 38 2 16 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4416 ordered_query1370 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0469 (by decide +kernel) )) scalar065_10)

theorem coefficient_1610_1238 :
    rowColumnCheck integerGrams directData pair1610 1238 = true :=
  row_decoded_column integerGrams directData pair1610 pair1238 1238 pair_query1238.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1610 pair1238 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1610 pair1238 30 65 21 62 0 0 0 0 0 pair_query1610.permutations pair_query1238.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1610 pair1238 1610 1238 18 2 9 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1610 pair_query1238 holo_map018 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 21
    62 65 102 2 24 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2031 ordered_query4219 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0679 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 62 21 65 116 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2072 ordered_query1472 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 21 62 30 116 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4376 ordered_query4184
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 62 21 30 102 2 16 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4417 ordered_query1437 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0469 (by decide +kernel) )) scalar065_10)

theorem coefficient_1610_1284 :
    rowColumnCheck integerGrams directData pair1610 1284 = true :=
  row_decoded_column integerGrams directData pair1610 pair1284 1284 pair_query1284.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1610 pair1284 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1610 pair1284 30 65 22 63 0 0 0 0 0 pair_query1610.permutations pair_query1284.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1610 pair1284 1610 1284 18 2 9 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1610 pair_query1284 holo_map018 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 22
    63 65 98 2 24 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2032 ordered_query4286 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0679 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 63 22 65 112 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2073 ordered_query1539 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 22 63 30 112 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4377 ordered_query4251
    First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 63 22 30 98 2 16 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4418 ordered_query1504 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0469 (by decide +kernel) )) scalar065_10)

theorem coefficient_1610_1331 :
    rowColumnCheck integerGrams directData pair1610 1331 = true :=
  row_decoded_column integerGrams directData pair1610 pair1331 1331 pair_query1331.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1610 pair1331 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1610 pair1331 30 65 23 66 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query1610.permutations
    pair_query1331.permutations (row_hnum_of_cached_queries integerGrams directData pair1610 pair1331 1610 1331 18 2 9 8 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query1610
    pair_query1331 holo_map018 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 23 66 65 2 1 30 39 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query2033 ordered_query4487 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1239 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 66 23 65 16 1 9 8 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query2076 ordered_query1606 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0368 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 23 66 30 16 1 18 19 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query4378 ordered_query4452 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0739 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 65 66 23 30 2 1 29 20 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query4421 ordered_query1571
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1180 (by decide +kernel) )) scalar030_02)

theorem coefficient_1610_1610 :
    rowColumnCheck integerGrams directData pair1610 1610 = true :=
  row_decoded_column integerGrams directData pair1610 pair1610 1610 pair_query1610.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1610 pair1610 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1610 pair1610 30 65 30 65 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query1610.permutations
    pair_query1610.permutations (row_hnum_of_cached_queries integerGrams directData pair1610 pair1610 1610 1610 18 2 9 9 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query1610
    pair_query1610 holo_map018 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 30 65 65 0 0 30 65 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query2040 ordered_query4420 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2075 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 65 30 65 18 2 9 9 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query2075 ordered_query2075 First066Data.first066_mixed_map018
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 30 65 30 18 2 18 18 28 1 1 63741653052967504025033587965
    63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query4385 ordered_query4385 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 65 65 30 30 0 0 65 30 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query4420 ordered_query2040
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4385 (by decide +kernel) )) scalar047_03)

theorem coefficient_1610_1830 :
    rowColumnCheck integerGrams directData pair1610 1830 = true :=
  row_decoded_column integerGrams directData pair1610 pair1830 1830 pair_query1830.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1610 pair1830 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1610 pair1830 30 65 37 54 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query1610.permutations
    pair_query1830.permutations (row_hnum_of_cached_queries integerGrams directData pair1610 pair1830 1610 1830 18 2 9 11 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query1610
    pair_query1830 holo_map018 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 37 54 65 33 2 1 23 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query2047 ordered_query3683 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0051 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 54 37 65 51 2 9 20 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query2064 ordered_query2544 First066Data.first066_mixed_map051
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 37 54 30 51 2 25 18 28 (-1) (-1) (-34242231940427512342629963675)
    (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query4392 ordered_query3648 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 65 54 37 30 33 2 26 10 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query4409 ordered_query2509
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738 (by decide +kernel) )) scalar047_00)

theorem coefficient_1610_2005 :
    rowColumnCheck integerGrams directData pair1610 2005 = true :=
  row_decoded_column integerGrams directData pair1610 pair2005 2005 pair_query2005.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1610 pair2005 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1610
    pair2005 30 65 44 47 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query1610.permutations pair_query2005.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1610 pair2005 1610 2005 18 2 9 10 14 1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query1610 pair_query2005 holo_map018
    holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 44 47 65 35 2 9 20 28 (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
    ordered_query2054 ordered_query3214 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 47
    44 65 49 2 1 23 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query2057 ordered_query3013 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 44 47 30 49 2 26 10 28 1 1 8754044484232528676503037730 8754044484232528676503037730
    IntegerQuarticData.mixed2 ordered_query4399 ordered_query3179 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 47 44 30 35 2 25 18 28 1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query4402 ordered_query2978 First066Data.first066_mixed_map035
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718 (by decide +kernel) )) scalar030_01)

theorem coefficient_1610_2036 :
    rowColumnCheck integerGrams directData pair1610 2036 = true :=
  row_decoded_column integerGrams directData pair1610 pair2036 2036 pair_query2036.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1610 pair2036 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1610 pair2036 30 65 45 56 0 0 0 0 0 pair_query1610.permutations pair_query2036.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1610 pair2036 1610 2036 18 2 9 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1610 pair_query2036 holo_map018 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 45 56 65 3 2 9 23 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2055 ordered_query3817 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0275 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 56 45 65 17 1 9 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2066 ordered_query3080 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0388 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 45 56 30 17 1 38 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4400 ordered_query3782
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1539 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 56 45 30 3 2 26 18 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4411 ordered_query3045 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) )) scalar065_10)

theorem coefficient_1610_2056 :
    rowColumnCheck integerGrams directData pair1610 2056 = true :=
  row_decoded_column integerGrams directData pair1610 pair2056 2056 pair_query2056.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1610 pair2056 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1610 pair2056 30 65 46 55 0 0 0 0 0 pair_query1610.permutations pair_query2056.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1610 pair2056 1610 2056 18 2 9 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1610 pair_query2056 holo_map018 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 46 55 65 1 1 9 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2056 ordered_query3750 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0388 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 55 46 65 19 2 9 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2065 ordered_query3147 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 46 55 30 19 2 26 18 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4401 ordered_query3715
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 55 46 30 1 1 38 19 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4410 ordered_query3112 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1539 (by decide +kernel) )) scalar065_10)

theorem coefficient_1611_0057 :
    rowColumnCheck integerGrams directData pair1611 57 = true :=
  row_decoded_column integerGrams directData pair1611 pair0057 57 pair_query0057.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1611 pair0057 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1611 pair0057 30 66 0 57 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query1611.permutations
    pair_query0057.permutations (row_hnum_of_cached_queries integerGrams directData pair1611 pair0057 1611 57 16 1 9 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query1611
    pair_query0057 holo_map016 holo_dim1 holo_nums1 entry_holo1_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 0 57 66 32 1 10 9 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query2010 ordered_query3885 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0409 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 57 0 66 48 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query2067 ordered_query0066 First066Data.first066_mixed_map048
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 0 57 30 48 2 17 10 28 1 1 (-9808475202645393100055769540)
    (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query4422 ordered_query3849 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 57 0 30 32 1 19 0 40 1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query4479 ordered_query0030
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0760 (by decide +kernel) )) scalar057_05)

theorem coefficient_1611_0124 :
    rowColumnCheck integerGrams directData pair1611 124 = true :=
  row_decoded_column integerGrams directData pair1611 pair0124 124 pair_query0124.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1611 pair0124 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1611
    pair0124 30 66 1 58 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1611.permutations pair_query0124.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1611 pair0124 1611 124 16 1 9 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1611 pair_query0124 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 1 58 66 40 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2011 ordered_query3952 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 58
    1 66 56 3 1 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2068 ordered_query0133 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 1 58 30 56 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query4423 ordered_query3916 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 58
    1 30 40 2 16 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4480 ordered_query0097 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0449 (by decide +kernel) )) scalar057_04)

theorem coefficient_1611_0190 :
    rowColumnCheck integerGrams directData pair1611 190 = true :=
  row_decoded_column integerGrams directData pair1611 pair0190 190 pair_query0190.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1611 pair0190 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1611
    pair0190 30 66 2 59 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1611.permutations pair_query0190.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1611 pair0190 1611 190 16 1 9 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1611 pair_query0190 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 2 59 66 168 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2012 ordered_query4019 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 59
    2 66 184 3 1 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2069 ordered_query0200 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 2 59 30 184 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query4424 ordered_query3983 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 59
    2 30 168 2 16 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4481 ordered_query0164 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0449 (by decide +kernel) )) scalar057_04)

theorem coefficient_1611_0255 :
    rowColumnCheck integerGrams directData pair1611 255 = true :=
  row_decoded_column integerGrams directData pair1611 pair0255 255 pair_query0255.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1611 pair0255 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1611
    pair0255 30 66 3 60 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1611.permutations pair_query0255.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1611 pair0255 1611 255 16 1 9 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1611 pair_query0255 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 3 60 66 160 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2013 ordered_query4086 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 60
    3 66 176 3 1 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2070 ordered_query0267 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 3 60 30 176 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query4425 ordered_query4050 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 60
    3 30 160 2 16 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4482 ordered_query0231 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0449 (by decide +kernel) )) scalar057_04)

theorem coefficient_1611_0319 :
    rowColumnCheck integerGrams directData pair1611 319 = true :=
  row_decoded_column integerGrams directData pair1611 pair0319 319 pair_query0319.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1611 pair0319 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1611
    pair0319 30 66 4 61 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1611.permutations pair_query0319.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1611 pair0319 1611 319 16 1 9 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1611 pair_query0319 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 4 61 66 36 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2014 ordered_query4153 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 61
    4 66 52 3 1 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2071 ordered_query0334 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 4 61 30 52 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query4426 ordered_query4117 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 61
    4 30 36 2 16 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4483 ordered_query0298 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0449 (by decide +kernel) )) scalar057_04)

theorem coefficient_1611_0562 :
    rowColumnCheck integerGrams directData pair1611 562 = true :=
  row_decoded_column integerGrams directData pair1611 pair0562 562 pair_query0562.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1611 pair0562 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1611
    pair0562 30 66 8 62 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1611.permutations pair_query0562.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1611 pair0562 1611 562 16 1 9 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1611 pair_query0562 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 8 62 66 100 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2018 ordered_query4220 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 62
    8 66 116 3 1 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2072 ordered_query0602 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 8 62 30 116 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query4430 ordered_query4184 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 62
    8 30 100 2 16 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4484 ordered_query0566 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0449 (by decide +kernel) )) scalar057_04)

theorem coefficient_1611_0789 :
    rowColumnCheck integerGrams directData pair1611 789 = true :=
  row_decoded_column integerGrams directData pair1611 pair0789 789 pair_query0789.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1611 pair0789 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1611
    pair0789 30 66 12 63 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1611.permutations pair_query0789.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1611 pair0789 1611 789 16 1 9 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1611 pair_query0789 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 12 63 66 96 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2022 ordered_query4287 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 63
    12 66 112 3 1 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2073 ordered_query0870 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 12 63 30 112 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250
    IntegerQuarticData.mixed3 ordered_query4434 ordered_query4251 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 63 12 30 96 2 16 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4485 ordered_query0834 First066Data.first066_mixed_map096
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0449 (by decide +kernel) )) scalar057_04)

theorem coefficient_1611_1000 :
    rowColumnCheck integerGrams directData pair1611 1000 = true :=
  row_decoded_column integerGrams directData pair1611 pair1000 1000 pair_query1000.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1611 pair1000 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1611 pair1000 30 66 16 64 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query1611.permutations
    pair_query1000.permutations (row_hnum_of_cached_queries integerGrams directData pair1611 pair1000 1611 1000 16 1 9 7 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query1611
    pair_query1000 holo_map016 holo_dim1 holo_nums1 entry_holo1_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 16 64 66 34 1 30 29 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2026 ordered_query4354 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 64 16 66 50 2 9 8 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query2074 ordered_query1138
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 16 64 30 50 2 19 18 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query4438 ordered_query4318 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0550 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 64 16 30 34 1 39 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
    ordered_query4486 ordered_query1102 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1580 (by decide +kernel) )) scalar057_01)

theorem coefficient_1611_1330 :
    rowColumnCheck integerGrams directData pair1611 1330 = true :=
  row_decoded_column integerGrams directData pair1611 pair1330 1330 pair_query1330.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1611 pair1330 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1611 pair1330 30 66 23 65 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query1611.permutations
    pair_query1330.permutations (row_hnum_of_cached_queries integerGrams directData pair1611 pair1330 1611 1330 16 1 9 8 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query1611
    pair_query1330 holo_map016 holo_dim1 holo_nums1 entry_holo1_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 23 65 66 2 1 30 29 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query2033 ordered_query4421 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1229 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 65 23 66 18 2 9 8 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query2075 ordered_query1607 First066Data.first066_mixed_map018
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 23 65 30 18 2 19 18 28 1 1 (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query4445 ordered_query4385 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0550 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 65 23 30 2 1 39 20 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query4487 ordered_query1571
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1580 (by decide +kernel) )) scalar057_01)

theorem coefficient_1611_1611 :
    rowColumnCheck integerGrams directData pair1611 1611 = true :=
  row_decoded_column integerGrams directData pair1611 pair1611 1611 pair_query1611.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1611 pair1611 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1611 pair1611 30 66 30 66 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query1611.permutations
    pair_query1611.permutations (row_hnum_of_cached_queries integerGrams directData pair1611 pair1611 1611 1611 16 1 9 9 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query1611
    pair_query1611 holo_map016 holo_dim1 holo_nums1 entry_holo1_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 30 66 66 0 0 30 66 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query2040 ordered_query4488 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2076 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 66 30 66 16 1 9 9 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query2076 ordered_query2076 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0369 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 30 66 30 16 1 19 19 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query4452 ordered_query4452 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0779 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 66 30 30 0 0 66 30 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query4488 ordered_query2040
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4452 (by decide +kernel) )) scalar057_06)

theorem coefficient_1611_1823 :
    rowColumnCheck integerGrams directData pair1611 1823 = true :=
  row_decoded_column integerGrams directData pair1611 pair1823 1823 pair_query1823.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1611 pair1823 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1611 pair1823 30 66 37 47 0 0 0 0 0 pair_query1611.permutations pair_query1823.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1611 pair1823 1611 1823 16 1 9 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1611 pair_query1823 holo_map016 holo_dim1 holo_nums1 entry_holo1_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 37 47 66 33 2 1 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2047 ordered_query3215 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 47 37 66 49 2 1 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2057 ordered_query2545 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 37 47 30 49 2 25 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4459 ordered_query3179
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 47 37 30 33 2 25 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4469 ordered_query2509 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
