/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First051/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First051/ColumnBatches/Batch001.coefficient_2144_0395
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2144_0395 :
    rowColumnCheck integerGrams directData pair2144 395 = true :=
  row_decoded_column integerGrams directData pair2144 pair0395 395 pair_query0395.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2144 pair0395 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2144 pair0395 51 53 6 14 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2144.permutations
    pair_query0395.permutations (row_hnum_of_cached_queries integerGrams directData pair2144 pair0395 2144 395 68 1 18 12 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query2144 pair_query0395 holo_map068 holo_dim1 holo_nums1 entry_holo1_0372 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 6 14 53 153 2 11 4 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3423 ordered_query0991 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0312 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 14 6 53 221 3 12 5 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3431 ordered_query0455 mixed_map221
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0221 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 6 14 51 221 3 13 6 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3557 ordered_query0989 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 14 6 51 153 2 13 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3565 ordered_query0453 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0366 (by decide +kernel) )) scalar065_12)

theorem coefficient_2144_0456 :
    rowColumnCheck integerGrams directData pair2144 456 = true :=
  row_decoded_column integerGrams directData pair2144 pair0456 456 pair_query0456.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2144 pair0456 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2144 pair0456 51 53 7 15 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2144.permutations
    pair_query0456.permutations (row_hnum_of_cached_queries integerGrams directData pair2144 pair0456 2144 456 68 1 18 13 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query2144 pair_query0456 holo_map068 holo_dim1 holo_nums1 entry_holo1_0373 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 7 15 53 145 2 11 4 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3424 ordered_query1058 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0312 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 15 7 53 213 3 12 5 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3432 ordered_query0522 mixed_map213
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0221 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 7 15 51 213 3 13 6 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3558 ordered_query1056 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 15 7 51 145 2 13 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3566 ordered_query0520 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0366 (by decide +kernel) )) scalar065_12)

theorem coefficient_2144_0957 :
    rowColumnCheck integerGrams directData pair2144 957 = true :=
  row_decoded_column integerGrams directData pair2144 pair0957 957 pair_query0957.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2144 pair0957 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2144 pair0957 51 53 16 21 0 0 0 0 0 pair_query2144.permutations pair_query0957.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2144 pair0957 2144 957 68 1 18 4 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2144 pair_query0957 holo_map068 holo_dim1 holo_nums1 entry_holo1_0364 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    16 21 53 23 3 8 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3433 ordered_query1460 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0147 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 21 16 53 83 3 10 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3438 ordered_query1125 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 16 21 51 83 3 8 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3567 ordered_query1458 mixed_map083 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 21 16 51 23 3 10 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3572 ordered_query1123 mixed_map023
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0181 (by decide +kernel) )) scalar065_10)

theorem coefficient_2144_1152 :
    rowColumnCheck integerGrams directData pair2144 1152 = true :=
  row_decoded_column integerGrams directData pair2144 pair1152 1152 pair_query1152.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2144 pair1152 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2144 pair1152 51 53 20 22 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2144.permutations
    pair_query1152.permutations (row_hnum_of_cached_queries integerGrams directData pair2144 pair1152 2144 1152 68 1 18 14 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query2144 pair_query1152 holo_map068 holo_dim1 holo_nums1 entry_holo1_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 20 22 53 19 2 14 7 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3437 ordered_query1527 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0399 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 22 20 53 87 3 9 3 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3439 ordered_query1393 mixed_map087
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 20 22 51 87 3 10 4 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3571 ordered_query1525 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0184 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 22 20 51 19 2 16 5 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3573 ordered_query1391
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0453 (by decide +kernel) )) scalar065_12)

theorem coefficient_2144_1293 :
    rowColumnCheck integerGrams directData pair2144 1293 = true :=
  row_decoded_column integerGrams directData pair2144 pair1293 1293 pair_query1293.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2144 pair1293 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2144 pair1293 51 53 23 28 0 0 0 0 0 pair_query2144.permutations pair_query1293.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2144 pair1293 2144 1293 68 1 18 5 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2144 pair_query1293 holo_map068 holo_dim1 holo_nums1 entry_holo1_0365 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    51 23 28 53 55 3 8 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3440 ordered_query1929 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0147 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 28 23 53 115 3 10 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3445 ordered_query1594 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 23 28 51 115 3 8 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3574 ordered_query1927 mixed_map115 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 28 23 51 55 3 10 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3579 ordered_query1592 mixed_map055
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0181 (by decide +kernel) )) scalar065_10)

theorem coefficient_2144_1460 :
    rowColumnCheck integerGrams directData pair2144 1460 = true :=
  row_decoded_column integerGrams directData pair2144 pair1460 1460 pair_query1460.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2144 pair1460 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2144 pair1460 51 53 27 29 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2144.permutations
    pair_query1460.permutations (row_hnum_of_cached_queries integerGrams directData pair2144 pair1460 2144 1460 68 1 18 15 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query2144 pair_query1460 holo_map068 holo_dim1 holo_nums1 entry_holo1_0375 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 27 29 53 51 2 14 7 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3444 ordered_query1996 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0399 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 29 27 53 119 3 9 3 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3446 ordered_query1862 mixed_map119
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 27 29 51 119 3 10 4 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3578 ordered_query1994 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0184 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 29 27 51 51 2 16 5 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3580 ordered_query1860
    First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0453 (by decide +kernel) )) scalar065_12)

theorem coefficient_2144_1580 :
    rowColumnCheck integerGrams directData pair2144 1580 = true :=
  row_decoded_column integerGrams directData pair2144 pair1580 1580 pair_query1580.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2144 pair1580 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2144 pair1580 51 53 30 35 0 0 0 0 0 pair_query2144.permutations pair_query1580.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2144 pair1580 2144 1580 68 1 18 6 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2144 pair_query1580 holo_map068 holo_dim1 holo_nums1 entry_holo1_0366 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    51 30 35 53 53 3 8 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3447 ordered_query2398 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0147 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 35 30 53 113 3 10 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3452 ordered_query2063 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 30 35 51 113 3 8 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3581 ordered_query2396
    First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 35 30 51 53 3 10 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3586 ordered_query2061 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0181 (by decide +kernel) )) scalar065_10)

theorem coefficient_2144_1719 :
    rowColumnCheck integerGrams directData pair2144 1719 = true :=
  row_decoded_column integerGrams directData pair2144 pair1719 1719 pair_query1719.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2144 pair1719 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2144 pair1719 51 53 34 36 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2144.permutations
    pair_query1719.permutations (row_hnum_of_cached_queries integerGrams directData pair2144 pair1719 2144 1719 68 1 18 16 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query2144 pair_query1719 holo_map068 holo_dim1 holo_nums1 entry_holo1_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 34 36 53 49 2 14 7 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3451 ordered_query2465 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0399 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 36 34 53 117 3 9 3 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3453 ordered_query2331
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 34 36 51 117 3 10 4 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3585 ordered_query2463 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 36 34 51 49 2 16 5 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3587
    ordered_query2329 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0453 (by decide +kernel) )) scalar065_12)

theorem coefficient_2144_1818 :
    rowColumnCheck integerGrams directData pair2144 1818 = true :=
  row_decoded_column integerGrams directData pair2144 pair1818 1818 pair_query1818.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2144 pair1818 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2144 pair1818 51 53 37 42 0 0 0 0 0 pair_query2144.permutations pair_query1818.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2144 pair1818 2144 1818 68 1 18 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2144 pair_query1818 holo_map068 holo_dim1 holo_nums1 entry_holo1_0367 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    51 37 42 53 20 2 21 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3454 ordered_query2867 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0614
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 42 37 53 80 2 23 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3459 ordered_query2532 First066Data.first066_mixed_map080
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0668 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 37 42 51 80 2 21 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2
    ordered_query3588 ordered_query2865 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0614 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 42
    37 51 20 2 23 24 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3593 ordered_query2530 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0668 (by decide +kernel)
    )) scalar065_10)

theorem coefficient_2144_1929 :
    rowColumnCheck integerGrams directData pair2144 1929 = true :=
  row_decoded_column integerGrams directData pair2144 pair1929 1929 pair_query1929.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2144 pair1929 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2144 pair1929 51 53 41 43 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query2144.permutations
    pair_query1929.permutations (row_hnum_of_cached_queries integerGrams directData pair2144 pair1929 2144 1929 68 1 18 17 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query2144
    pair_query1929 holo_map068 holo_dim1 holo_nums1 entry_holo1_0377 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 41 43 53 16 1 24 36 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query3458 ordered_query2934 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0996 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 43 41 53 84 2 22 26 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query3460 ordered_query2800 First066Data.first066_mixed_map084
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0642 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 41 43 51 84 2 23 27 28 1 1 (-12620605340809135930962641940)
    (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query3592 ordered_query2932 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0671 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 43 41 51 16 1 26 34 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query3594 ordered_query2798
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1074 (by decide +kernel) )) scalar065_13)

theorem coefficient_2144_2073 :
    rowColumnCheck integerGrams directData pair2144 2073 = true :=
  row_decoded_column integerGrams directData pair2144 pair2073 2073 pair_query2073.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2144 pair2073 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2144 pair2073 51 53 47 52 0 0 0 0 0 pair_query2144.permutations pair_query2073.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2144 pair2073 2144 2073 68 1 18 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2144 pair_query2073 holo_map068 holo_dim1 holo_nums1 entry_holo1_0368 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    51 47 52 53 4 1 18 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3464 ordered_query3537 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0748 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 52 47 53 64 1 38 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3469 ordered_query3202 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 47 52 51 64 1 18 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3598 ordered_query3535 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0748 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 52 47 51 4 1 38 8 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3603 ordered_query3200 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1528 (by decide +kernel) )) scalar065_10)

theorem coefficient_2144_2144 :
    rowColumnCheck integerGrams directData pair2144 2144 = true :=
  row_decoded_column integerGrams directData pair2144 pair2144 2144 pair_query2144.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2144 pair2144 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2144
    pair2144 51 53 51 53 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query2144.permutations pair_query2144.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2144 pair2144 2144 2144 68 1 18 18 20 (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query2144 pair_query2144 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0378 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 51 53 53 0 0 51 53 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query3468 ordered_query3604 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3470 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 53
    51 53 68 1 28 28 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query3470 ordered_query3470 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 51 53 51 68 1 38 38 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query3602
    ordered_query3602 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1558 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 53 51 51 0 0 53 51 67 1 1
    21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query3604 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3602 (by decide +kernel) )) scalar065_14)

theorem coefficient_2144_2228 :
    rowColumnCheck integerGrams directData pair2144 2228 = true :=
  row_decoded_column integerGrams directData pair2144 pair2228 2228 pair_query2228.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2144 pair2228 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2144 pair2228 51 53 57 62 0 0 0 0 0 pair_query2144.permutations pair_query2228.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2144 pair2228 2144 2228 68 1 18 9 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2144 pair_query2228 holo_map068 holo_dim1 holo_nums1 entry_holo1_0369 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    51 57 62 53 5 2 21 26 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3474 ordered_query4207 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0614 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 62 57 53 65 2 23 24 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3479 ordered_query3872 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0668 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 57 62 51 65 2 21 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3608 ordered_query4205 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0614 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 62 57 51 5 2 23 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3613 ordered_query3870 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0668 (by decide +kernel) )) scalar065_10)

theorem coefficient_2144_2259 :
    rowColumnCheck integerGrams directData pair2144 2259 = true :=
  row_decoded_column integerGrams directData pair2144 pair2259 2259 pair_query2259.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2144 pair2259 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2144 pair2259 51 53 61 63 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query2144.permutations
    pair_query2259.permutations (row_hnum_of_cached_queries integerGrams directData pair2144 pair2259 2144 2259 68 1 18 19 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query2144
    pair_query2259 holo_map068 holo_dim1 holo_nums1 entry_holo1_0379 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 61 63 53 1 1 24 36 40 1 1 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query3478 ordered_query4274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0996 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 63 61 53 69 2 22 26 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query3480 ordered_query4140 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0642 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 61 63 51 69 2 23 27 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query3612 ordered_query4272 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0671 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    63 61 51 1 1 26 34 40 1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query3614 ordered_query4138 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1074 (by decide +kernel) )) scalar065_13)

theorem coefficient_2145_0020 :
    rowColumnCheck integerGrams directData pair2145 20 = true :=
  row_decoded_column integerGrams directData pair2145 pair0020 20 pair_query0020.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2145 pair0020 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2145 pair0020 51 54 0 20 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query2145.permutations
    pair_query0020.permutations (row_hnum_of_cached_queries integerGrams directData pair2145 pair0020 2145 20 6 2 6 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query2145
    pair_query0020 holo_map006 holo_dim2 holo_nums2 entry_holo2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 0 20 54 21 2 17 5 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3417 ordered_query1394 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0481 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    20 0 54 19 2 14 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3437 ordered_query0054 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0392 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 0 20 51 19 2 17 5 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3618 ordered_query1391 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0481 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 54 20 0 51 21 2 14 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3638 ordered_query0051 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0392 (by decide +kernel) )) scalar063_04)

theorem coefficient_2145_0274 :
    rowColumnCheck integerGrams directData pair2145 274 = true :=
  row_decoded_column integerGrams directData pair2145 pair0274 274 pair_query0274.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2145 pair0274 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2145 pair0274 51 54 4 16 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query2145.permutations
    pair_query0274.permutations (row_hnum_of_cached_queries integerGrams directData pair2145 pair0274 2145 274 6 2 6 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query2145
    pair_query0274 holo_map006 holo_dim2 holo_nums2 entry_holo2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 4 16 54 17 1 14 7 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query3421 ordered_query1126 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0567 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 16 4 54 23 3 8 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3433 ordered_query0322 mixed_map023 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 4 16 51 23 3 11 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3622 ordered_query1123 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54
    16 4 51 17 1 17 4 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3634 ordered_query0319 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0684 (by decide +kernel) )) scalar063_03)

theorem coefficient_2145_0337 :
    rowColumnCheck integerGrams directData pair2145 337 = true :=
  row_decoded_column integerGrams directData pair2145 pair0337 337 pair_query0337.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2145 pair0337 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2145 pair0337 51 54 5 17 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2145.permutations
    pair_query0337.permutations (row_hnum_of_cached_queries integerGrams directData pair2145 pair0337 2145 337 6 2 6 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2145
    pair_query0337 holo_map006 holo_dim2 holo_nums2 entry_holo2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 5 17 54 25 2 11 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3422 ordered_query1193 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    17 5 54 31 4 4 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3434 ordered_query0389 mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 5 17 51 31 4 5 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3623
    ordered_query1190 mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 17 5 51 25 2 14 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3635 ordered_query0386 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0394
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2145_0399 :
    rowColumnCheck integerGrams directData pair2145 399 = true :=
  row_decoded_column integerGrams directData pair2145 pair0399 399 pair_query0399.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2145 pair0399 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2145 pair0399 51 54 6 18 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2145.permutations
    pair_query0399.permutations (row_hnum_of_cached_queries integerGrams directData pair2145 pair0399 2145 399 6 2 6 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2145
    pair_query0399 holo_map006 holo_dim2 holo_nums2 entry_holo2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 6 18 54 153 2 11 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3423 ordered_query1260 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    18 6 54 159 4 4 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3435 ordered_query0456 mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 6 18 51 159 4 5 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3624
    ordered_query1257 mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 18 6 51 153 2 14 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3636 ordered_query0453 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0394
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2145_0460 :
    rowColumnCheck integerGrams directData pair2145 460 = true :=
  row_decoded_column integerGrams directData pair2145 pair0460 460 pair_query0460.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2145 pair0460 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2145 pair0460 51 54 7 19 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2145.permutations
    pair_query0460.permutations (row_hnum_of_cached_queries integerGrams directData pair2145 pair0460 2145 460 6 2 6 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2145
    pair_query0460 holo_map006 holo_dim2 holo_nums2 entry_holo2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 7 19 54 145 2 11 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3424 ordered_query1327 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    19 7 54 151 4 4 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3436 ordered_query0523 mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 7 19 51 151 4 5 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3625
    ordered_query1324 mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 19 7 51 145 2 14 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3637 ordered_query0520 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0394
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2145_0522 :
    rowColumnCheck integerGrams directData pair2145 522 = true :=
  row_decoded_column integerGrams directData pair2145 pair0522 522 pair_query0522.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2145 pair0522 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2145 pair0522 51 54 8 22 0 0 0 0 0 pair_query2145.permutations pair_query0522.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2145 pair0522 2145 522 6 2 6 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2145 pair_query0522 holo_map006 holo_dim2 holo_nums2 entry_holo2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 8 22
    54 81 2 19 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3425 ordered_query1528 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0537 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 22 8 54 87 3 9 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3439 ordered_query0590 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0162
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 8 22 51 87 3 11 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3626 ordered_query1525 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 22 8 51 81 2 14 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3640 ordered_query0587 mixed_map081
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0400 (by decide +kernel) )) scalar065_10)

theorem coefficient_2145_0747 :
    rowColumnCheck integerGrams directData pair2145 747 = true :=
  row_decoded_column integerGrams directData pair2145 pair0747 747 pair_query0747.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2145 pair0747 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2145 pair0747 51 54 12 21 0 0 0 0 0 pair_query2145.permutations pair_query0747.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2145 pair0747 2145 747 6 2 6 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2145 pair_query0747 holo_map006 holo_dim2 holo_nums2 entry_holo2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 12
    21 54 85 2 18 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3429 ordered_query1461 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0509 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 21 12 54 83 3 10 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3438 ordered_query0858 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 12 21 51 83 3 11 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3630 ordered_query1458 mixed_map083 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 21 12 51 85 2 14 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3639 ordered_query0855 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0401 (by decide +kernel) )) scalar065_10)

theorem coefficient_2145_1299 :
    rowColumnCheck integerGrams directData pair2145 1299 = true :=
  row_decoded_column integerGrams directData pair2145 pair1299 1299 pair_query1299.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2145 pair1299 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2145 pair1299 51 54 23 34 0 0 0 0 0 pair_query2145.permutations pair_query1299.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2145 pair1299 2145 1299 6 2 6 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2145 pair_query1299 holo_map006 holo_dim2 holo_nums2 entry_holo2_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 23
    34 54 55 3 8 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3440 ordered_query2332 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0150 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 34 23 54 49 2 14 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3451 ordered_query1595 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0400 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 23 34 51 49 2 19 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3641 ordered_query2329
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0537 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 34 23 51 55 3 12 1 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3652 ordered_query1592 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_2145_1461 :
    rowColumnCheck integerGrams directData pair2145 1461 = true :=
  row_decoded_column integerGrams directData pair2145 pair1461 1461 pair_query1461.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2145 pair1461 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2145 pair1461 51 54 27 30 0 0 0 0 0 pair_query2145.permutations pair_query1461.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2145 pair1461 2145 1461 6 2 6 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2145 pair_query1461 holo_map006 holo_dim2 holo_nums2 entry_holo2_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 27
    30 54 51 2 14 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3444 ordered_query2064 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0401 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 30 27 54 53 3 8 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3447 ordered_query1863 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 27 30 51 53 3 13 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3645 ordered_query2061
    First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 30 27 51 51 2 18 5 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3648 ordered_query1860 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0509 (by decide +kernel) )) scalar065_10)

theorem coefficient_2145_1506 :
    rowColumnCheck integerGrams directData pair2145 1506 = true :=
  row_decoded_column integerGrams directData pair2145 pair1506 1506 pair_query1506.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2145 pair1506 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2145 pair1506 51 54 28 36 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2145.permutations
    pair_query1506.permutations (row_hnum_of_cached_queries integerGrams directData pair2145 pair1506 2145 1506 6 2 6 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2145
    pair_query1506 holo_map006 holo_dim2 holo_nums2 entry_holo2_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 28 36 54 115 3 10 6 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3445 ordered_query2466 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0186 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 36 28 54 117 3 9 5 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3453 ordered_query1930
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 28 36 51 117 3 13 4 18 (-1) (-1)
    (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3646 ordered_query2463 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0238 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 36 28 51 115 3 12 3 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
    ordered_query3654 ordered_query1927 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0219 (by decide +kernel) )) scalar063_02)

theorem coefficient_2145_1543 :
    rowColumnCheck integerGrams directData pair2145 1543 = true :=
  row_decoded_column integerGrams directData pair2145 pair1543 1543 pair_query1543.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2145 pair1543 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2145
    pair1543 51 54 29 35 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2145.permutations pair_query1543.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2145 pair1543 2145 1543 6 2 6 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2145 pair_query1543 holo_map006 holo_dim2
    holo_nums2 entry_holo2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 29 35 54 119 3 9 6 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3446 ordered_query2399 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 35 29 54 113 3 10 5 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3452 ordered_query1997 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 29 35 51 113 3 13 3 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3647
    ordered_query2396 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 35 29 51 119 3 12 4
    18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3653 ordered_query1994 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0220
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2145_1930 :
    rowColumnCheck integerGrams directData pair2145 1930 = true :=
  row_decoded_column integerGrams directData pair2145 pair1930 1930 pair_query1930.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2145 pair1930 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2145 pair1930 51 54 41 44 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2145.permutations
    pair_query1930.permutations (row_hnum_of_cached_queries integerGrams directData pair2145 pair1930 2145 1930 6 2 6 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2145
    pair_query1930 holo_map006 holo_dim2 holo_nums2 entry_holo2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 41 44 54 16 1 24 37 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3458 ordered_query3002 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0997 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 44 41 54 22 3 14 16 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3461 ordered_query2801
    First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 41 44 51 22 3 15 17 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3659 ordered_query2999 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 44 41 51 16 1 27 34 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query3662 ordered_query2798 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1114 (by decide +kernel) )) scalar063_00)

theorem coefficient_2145_2145 :
    rowColumnCheck integerGrams directData pair2145 2145 = true :=
  row_decoded_column integerGrams directData pair2145 pair2145 2145 pair_query2145.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2145 pair2145 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2145
    pair2145 51 54 51 54 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query2145.permutations pair_query2145.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2145 pair2145 2145 2145 6 2 6 6 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query2145 pair_query2145 holo_map006
    holo_dim2 holo_nums2 entry_holo2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 51 54 54 0 0 51 54 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query3468 ordered_query3672 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3471 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 54
    51 54 6 2 6 6 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3471 ordered_query3471 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 51 54 51 6 2 15 15 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3669
    ordered_query3669 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0435 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 54 51 51 0 0 54 51 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3672 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3669 (by decide +kernel) )) scalar063_06)

theorem coefficient_2145_2260 :
    rowColumnCheck integerGrams directData pair2145 2260 = true :=
  row_decoded_column integerGrams directData pair2145 pair2260 2260 pair_query2260.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2145 pair2260 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2145 pair2260 51 54 61 64 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2145.permutations
    pair_query2260.permutations (row_hnum_of_cached_queries integerGrams directData pair2145 pair2260 2145 2260 6 2 6 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2145
    pair_query2260 holo_map006 holo_dim2 holo_nums2 entry_holo2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 61 64 54 1 1 24 37 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query3478 ordered_query4342 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0997 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 64 61 54 7 3 14 16 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3481 ordered_query4141 mixed_map007 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 61 64 51 7 3 15 17 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885)
    IntegerQuarticData.mixed3 ordered_query3679 ordered_query4339 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54
    64 61 51 1 1 27 34 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3682 ordered_query4138 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1114 (by decide +kernel) )) scalar063_00)

theorem coefficient_2146_0027 :
    rowColumnCheck integerGrams directData pair2146 27 = true :=
  row_decoded_column integerGrams directData pair2146 pair0027 27 pair_query0027.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2146 pair0027 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2146 pair0027 51 55 0 27 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query2146.permutations
    pair_query0027.permutations (row_hnum_of_cached_queries integerGrams directData pair2146 pair0027 2146 27 38 2 6 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query2146
    pair_query0027 holo_map038 holo_dim2 holo_nums2 entry_holo2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 0 27 55 21 2 17 6 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3417 ordered_query1864 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0482 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    27 0 55 51 2 14 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3444 ordered_query0055 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0392 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 0 27 51 51 2 17 5 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3685 ordered_query1860 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0481 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 55 27 0 51 21 2 15 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3712 ordered_query0051 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0420 (by decide +kernel) )) scalar063_04)

theorem coefficient_2146_0281 :
    rowColumnCheck integerGrams directData pair2146 281 = true :=
  row_decoded_column integerGrams directData pair2146 pair0281 281 pair_query0281.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2146 pair0281 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2146 pair0281 51 55 4 23 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query2146.permutations
    pair_query0281.permutations (row_hnum_of_cached_queries integerGrams directData pair2146 pair0281 2146 281 38 2 6 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query2146
    pair_query0281 holo_map038 holo_dim2 holo_nums2 entry_holo2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 4 23 55 17 1 14 8 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query3421 ordered_query1596 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0568 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 23 4 55 55 3 8 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3440 ordered_query0323 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 4 23 51 55 3 11 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3689 ordered_query1592 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55
    23 4 51 17 1 18 4 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3708 ordered_query0319 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0724 (by decide +kernel) )) scalar063_03)

theorem coefficient_2146_0344 :
    rowColumnCheck integerGrams directData pair2146 344 = true :=
  row_decoded_column integerGrams directData pair2146 pair0344 344 pair_query0344.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2146 pair0344 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2146 pair0344 51 55 5 24 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2146.permutations
    pair_query0344.permutations (row_hnum_of_cached_queries integerGrams directData pair2146 pair0344 2146 344 38 2 6 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2146
    pair_query0344 holo_map038 holo_dim2 holo_nums2 entry_holo2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 5 24 55 25 2 11 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3422 ordered_query1663 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    24 5 55 63 4 4 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3441 ordered_query0390 mixed_map063 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 5 24 51 63 4 5 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3690
    ordered_query1659 mixed_map063 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 24 5 51 25 2 15 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3709 ordered_query0386 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0422
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2146_0406 :
    rowColumnCheck integerGrams directData pair2146 406 = true :=
  row_decoded_column integerGrams directData pair2146 pair0406 406 pair_query0406.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2146 pair0406 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2146 pair0406 51 55 6 25 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2146.permutations
    pair_query0406.permutations (row_hnum_of_cached_queries integerGrams directData pair2146 pair0406 2146 406 38 2 6 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2146
    pair_query0406 holo_map038 holo_dim2 holo_nums2 entry_holo2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 6 25 55 153 2 11 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3423 ordered_query1730 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    25 6 55 191 4 4 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3442 ordered_query0457 mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 6 25 51 191 4 5 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3691
    ordered_query1726 mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 25 6 51 153 2 15 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3710 ordered_query0453 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0422
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2146_0467 :
    rowColumnCheck integerGrams directData pair2146 467 = true :=
  row_decoded_column integerGrams directData pair2146 pair0467 467 pair_query0467.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2146 pair0467 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2146 pair0467 51 55 7 26 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2146.permutations
    pair_query0467.permutations (row_hnum_of_cached_queries integerGrams directData pair2146 pair0467 2146 467 38 2 6 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2146
    pair_query0467 holo_map038 holo_dim2 holo_nums2 entry_holo2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 7 26 55 145 2 11 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3424 ordered_query1797 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    26 7 55 183 4 4 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3443 ordered_query0524 mixed_map183 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 7 26 51 183 4 5 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3692
    ordered_query1793 mixed_map183 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 26 7 51 145 2 15 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3711 ordered_query0520 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0422
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2146_0529 :
    rowColumnCheck integerGrams directData pair2146 529 = true :=
  row_decoded_column integerGrams directData pair2146 pair0529 529 pair_query0529.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2146 pair0529 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2146 pair0529 51 55 8 29 0 0 0 0 0 pair_query2146.permutations pair_query0529.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2146 pair0529 2146 529 38 2 6 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2146 pair_query0529 holo_map038 holo_dim2 holo_nums2 entry_holo2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 8
    29 55 81 2 19 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3425 ordered_query1998 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0538 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 29 8 55 119 3 9 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3446 ordered_query0591 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 8 29 51 119 3 11 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3693 ordered_query1994 mixed_map119 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 29 8 51 81 2 15 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3714 ordered_query0587 mixed_map081
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0428 (by decide +kernel) )) scalar065_10)

theorem coefficient_2146_0754 :
    rowColumnCheck integerGrams directData pair2146 754 = true :=
  row_decoded_column integerGrams directData pair2146 pair0754 754 pair_query0754.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2146 pair0754 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2146 pair0754 51 55 12 28 0 0 0 0 0 pair_query2146.permutations pair_query0754.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2146 pair0754 2146 754 38 2 6 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2146 pair_query0754 holo_map038 holo_dim2 holo_nums2 entry_holo2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 12
    28 55 85 2 18 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3429 ordered_query1931 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0510 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 28 12 55 115 3 10 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3445 ordered_query0859 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 12 28 51 115 3 11 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3697 ordered_query1927 mixed_map115 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 28 12 51 85 2 15 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3713 ordered_query0855 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0429 (by decide +kernel) )) scalar065_10)

theorem coefficient_2146_0970 :
    rowColumnCheck integerGrams directData pair2146 970 = true :=
  row_decoded_column integerGrams directData pair2146 pair0970 970 pair_query0970.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2146 pair0970 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2146 pair0970 51 55 16 34 0 0 0 0 0 pair_query2146.permutations pair_query0970.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2146 pair0970 2146 970 38 2 6 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2146 pair_query0970 holo_map038 holo_dim2 holo_nums2 entry_holo2_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    16 34 55 23 3 8 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3433 ordered_query2333 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0150 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 34 16 55 49 2 14 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3451 ordered_query1127 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0401 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 16 34 51 49 2 18 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3701 ordered_query2329
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0509 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 34 16 51 23 3 12 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3719 ordered_query1123 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_2146_1160 :
    rowColumnCheck integerGrams directData pair2146 1160 = true :=
  row_decoded_column integerGrams directData pair2146 pair1160 1160 pair_query1160.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2146 pair1160 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2146 pair1160 51 55 20 30 0 0 0 0 0 pair_query2146.permutations pair_query1160.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2146 pair1160 2146 1160 38 2 6 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2146 pair_query1160 holo_map038 holo_dim2 holo_nums2 entry_holo2_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    51 20 30 55 19 2 14 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3437 ordered_query2065 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0401 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 30 20 55 53 3 8 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3447 ordered_query1395 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 20 30 51 53 3 12 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3705 ordered_query2061
    First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0217 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 30 20 51 19 2 18 5 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3715 ordered_query1391 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0509 (by decide +kernel) )) scalar065_10)

theorem coefficient_2146_1212 :
    rowColumnCheck integerGrams directData pair2146 1212 = true :=
  row_decoded_column integerGrams directData pair2146 pair1212 1212 pair_query1212.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2146 pair1212 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2146
    pair1212 51 55 21 36 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2146.permutations pair_query1212.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2146 pair1212 2146 1212 38 2 6 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2146 pair_query1212 holo_map038
    holo_dim2 holo_nums2 entry_holo2_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 21 36 55 83 3 10 6 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3438 ordered_query2467 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 36 21 55 117 3 9 6 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3453 ordered_query1462 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 21 36 51 117 3 12 4 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3706
    ordered_query2463 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0220 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 36 21 51 83 3 12 3 18
    1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3721 ordered_query1458 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0219
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2146_1256 :
    rowColumnCheck integerGrams directData pair2146 1256 = true :=
  row_decoded_column integerGrams directData pair2146 pair1256 1256 pair_query1256.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2146 pair1256 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2146 pair1256 51 55 22 35 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2146.permutations
    pair_query1256.permutations (row_hnum_of_cached_queries integerGrams directData pair2146 pair1256 2146 1256 38 2 6 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2146
    pair_query1256 holo_map038 holo_dim2 holo_nums2 entry_holo2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 22 35 55 87 3 9 6 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3439 ordered_query2400 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    35 22 55 113 3 10 6 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3452 ordered_query1529 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 22 35 51 113 3 12 3 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3707 ordered_query2396 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0219 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 55 35 22 51 87 3 12 4 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3720 ordered_query1525 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0220 (by decide +kernel) )) scalar063_02)

theorem coefficient_2146_1931 :
    rowColumnCheck integerGrams directData pair2146 1931 = true :=
  row_decoded_column integerGrams directData pair2146 pair1931 1931 pair_query1931.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2146 pair1931 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2146 pair1931 51 55 41 45 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2146.permutations
    pair_query1931.permutations (row_hnum_of_cached_queries integerGrams directData pair2146 pair1931 2146 1931 38 2 6 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2146
    pair_query1931 holo_map038 holo_dim2 holo_nums2 entry_holo2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 41 45 55 16 1 24 38 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3458 ordered_query3070 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0998 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 45 41 55 54 3 14 16 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3462 ordered_query2802
    First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 41 45 51 54 3 15 17 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3726 ordered_query3066 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 45 41 51 16 1 28 34 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query3730 ordered_query2798 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1154 (by decide +kernel) )) scalar063_00)

theorem coefficient_2146_2146 :
    rowColumnCheck integerGrams directData pair2146 2146 = true :=
  row_decoded_column integerGrams directData pair2146 pair2146 2146 pair_query2146.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2146 pair2146 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2146
    pair2146 51 55 51 55 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query2146.permutations pair_query2146.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2146 pair2146 2146 2146 38 2 6 6 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query2146 pair_query2146 holo_map038
    holo_dim2 holo_nums2 entry_holo2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 51 55 55 0 0 51 55 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query3468 ordered_query3740 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3472 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 55
    51 55 38 2 6 6 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3472 ordered_query3472 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 51 55 51 38 2 15 15 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3736
    ordered_query3736 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0435 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 55 51 51 0 0 55 51 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3740 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3736 (by decide +kernel) )) scalar063_06)

theorem coefficient_2146_2261 :
    rowColumnCheck integerGrams directData pair2146 2261 = true :=
  row_decoded_column integerGrams directData pair2146 pair2261 2261 pair_query2261.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2146 pair2261 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2146 pair2261 51 55 61 65 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2146.permutations
    pair_query2261.permutations (row_hnum_of_cached_queries integerGrams directData pair2146 pair2261 2146 2261 38 2 6 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2146
    pair_query2261 holo_map038 holo_dim2 holo_nums2 entry_holo2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 61 65 55 1 1 24 38 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query3478 ordered_query4410 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0998 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 65 61 55 39 3 14 16 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3482 ordered_query4142 mixed_map039 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 61 65 51 39 3 15 17 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885)
    IntegerQuarticData.mixed3 ordered_query3746 ordered_query4406 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55
    65 61 51 1 1 28 34 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3750 ordered_query4138 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1154 (by decide +kernel) )) scalar063_00)

theorem coefficient_2147_0034 :
    rowColumnCheck integerGrams directData pair2147 34 = true :=
  row_decoded_column integerGrams directData pair2147 pair0034 34 pair_query0034.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2147 pair0034 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2147 pair0034 51 56 0 34 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query2147.permutations
    pair_query0034.permutations (row_hnum_of_cached_queries integerGrams directData pair2147 pair0034 2147 34 36 2 6 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query2147
    pair_query0034 holo_map036 holo_dim2 holo_nums2 entry_holo2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 0 34 56 21 2 17 7 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3417 ordered_query2334 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0483 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    34 0 56 49 2 14 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3451 ordered_query0056 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0392 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 0 34 51 49 2 17 5 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3752 ordered_query2329 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0481 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 56 34 0 51 21 2 16 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3786 ordered_query0051 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0448 (by decide +kernel) )) scalar063_04)

theorem coefficient_2147_0288 :
    rowColumnCheck integerGrams directData pair2147 288 = true :=
  row_decoded_column integerGrams directData pair2147 pair0288 288 pair_query0288.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2147 pair0288 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2147 pair0288 51 56 4 30 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query2147.permutations
    pair_query0288.permutations (row_hnum_of_cached_queries integerGrams directData pair2147 pair0288 2147 288 36 2 6 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query2147
    pair_query0288 holo_map036 holo_dim2 holo_nums2 entry_holo2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 4 30 56 17 1 14 9 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query3421 ordered_query2066 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0569 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 30 4 56 53 3 8 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3447 ordered_query0324 First066Data.first066_mixed_map053
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 4 30 51 53 3 11 1 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3756 ordered_query2061 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0199 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 56 30 4 51 17 1 19 4 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3782 ordered_query0319 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0764 (by decide +kernel) )) scalar063_03)

theorem coefficient_2147_0351 :
    rowColumnCheck integerGrams directData pair2147 351 = true :=
  row_decoded_column integerGrams directData pair2147 pair0351 351 pair_query0351.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2147 pair0351 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2147 pair0351 51 56 5 31 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2147.permutations
    pair_query0351.permutations (row_hnum_of_cached_queries integerGrams directData pair2147 pair0351 2147 351 36 2 6 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2147
    pair_query0351 holo_map036 holo_dim2 holo_nums2 entry_holo2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 5 31 56 25 2 11 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3422 ordered_query2133 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    31 5 56 61 4 4 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3448 ordered_query0391 mixed_map061 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 5 31 51 61 4 5 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3757
    ordered_query2128 mixed_map061 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 31 5 51 25 2 16 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3783 ordered_query0386 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0450
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2147_0413 :
    rowColumnCheck integerGrams directData pair2147 413 = true :=
  row_decoded_column integerGrams directData pair2147 pair0413 413 pair_query0413.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2147 pair0413 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2147 pair0413 51 56 6 32 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2147.permutations
    pair_query0413.permutations (row_hnum_of_cached_queries integerGrams directData pair2147 pair0413 2147 413 36 2 6 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2147
    pair_query0413 holo_map036 holo_dim2 holo_nums2 entry_holo2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 6 32 56 153 2 11 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3423 ordered_query2200 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    32 6 56 189 4 4 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3449 ordered_query0458 mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 6 32 51 189 4 5 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3758
    ordered_query2195 mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 32 6 51 153 2 16 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3784 ordered_query0453 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0450
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2147_0474 :
    rowColumnCheck integerGrams directData pair2147 474 = true :=
  row_decoded_column integerGrams directData pair2147 pair0474 474 pair_query0474.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2147 pair0474 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2147 pair0474 51 56 7 33 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2147.permutations
    pair_query0474.permutations (row_hnum_of_cached_queries integerGrams directData pair2147 pair0474 2147 474 36 2 6 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2147
    pair_query0474 holo_map036 holo_dim2 holo_nums2 entry_holo2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 7 33 56 145 2 11 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3424 ordered_query2267 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    33 7 56 181 4 4 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3450 ordered_query0525 mixed_map181 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 7 33 51 181 4 5 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3759
    ordered_query2262 mixed_map181 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 33 7 51 145 2 16 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3785 ordered_query0520 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0450
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2147_0536 :
    rowColumnCheck integerGrams directData pair2147 536 = true :=
  row_decoded_column integerGrams directData pair2147 pair0536 536 pair_query0536.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2147 pair0536 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2147 pair0536 51 56 8 36 0 0 0 0 0 pair_query2147.permutations pair_query0536.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2147 pair0536 2147 536 36 2 6 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2147 pair_query0536 holo_map036 holo_dim2 holo_nums2 entry_holo2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 8
    36 56 81 2 19 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3425 ordered_query2468 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0539 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 36 8 56 117 3 9 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3453 ordered_query0592 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 8 36 51 117 3 11 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3760 ordered_query2463
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 36 8 51 81 2 16 8 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3788 ordered_query0587 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0456 (by decide +kernel) )) scalar065_10)

theorem coefficient_2147_0761 :
    rowColumnCheck integerGrams directData pair2147 761 = true :=
  row_decoded_column integerGrams directData pair2147 pair0761 761 pair_query0761.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2147 pair0761 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2147 pair0761 51 56 12 35 0 0 0 0 0 pair_query2147.permutations pair_query0761.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2147 pair0761 2147 761 36 2 6 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2147 pair_query0761 holo_map036 holo_dim2 holo_nums2 entry_holo2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 12
    35 56 85 2 18 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3429 ordered_query2401 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0511 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 35 12 56 113 3 10 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3452 ordered_query0860 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 12 35 51 113 3 11 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3764 ordered_query2396
    First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 35 12 51 85 2 16 9 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3787 ordered_query0855 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0457 (by decide +kernel) )) scalar065_10)

theorem coefficient_2147_0963 :
    rowColumnCheck integerGrams directData pair2147 963 = true :=
  row_decoded_column integerGrams directData pair2147 pair0963 963 pair_query0963.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2147 pair0963 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2147 pair0963 51 56 16 27 0 0 0 0 0 pair_query2147.permutations pair_query0963.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2147 pair0963 2147 963 36 2 6 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2147 pair_query0963 holo_map036 holo_dim2 holo_nums2 entry_holo2_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    16 27 56 23 3 8 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3433 ordered_query1865 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0149 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 27 16 56 51 2 14 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3444 ordered_query1128 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0400 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 16 27 51 51 2 19 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3768 ordered_query1860
    First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0537 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 27 16 51 23 3 13 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3779 ordered_query1123 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0235 (by decide +kernel) )) scalar065_10)

theorem coefficient_2147_1153 :
    rowColumnCheck integerGrams directData pair2147 1153 = true :=
  row_decoded_column integerGrams directData pair2147 pair1153 1153 pair_query1153.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2147 pair1153 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2147 pair1153 51 56 20 23 0 0 0 0 0 pair_query2147.permutations pair_query1153.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2147 pair1153 2147 1153 36 2 6 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2147 pair_query1153 holo_map036 holo_dim2 holo_nums2 entry_holo2_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    51 20 23 56 19 2 14 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3437 ordered_query1597 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0400 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 23 20 56 55 3 8 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3440 ordered_query1396 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 20 23 51 55 3 13 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3772 ordered_query1592 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 23 20 51 19 2 19 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3775 ordered_query1391
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0537 (by decide +kernel) )) scalar065_10)

theorem coefficient_2147_1205 :
    rowColumnCheck integerGrams directData pair2147 1205 = true :=
  row_decoded_column integerGrams directData pair2147 pair1205 1205 pair_query1205.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2147 pair1205 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2147 pair1205 51 56 21 29 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2147.permutations
    pair_query1205.permutations (row_hnum_of_cached_queries integerGrams directData pair2147 pair1205 2147 1205 36 2 6 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2147
    pair_query1205 holo_map036 holo_dim2 holo_nums2 entry_holo2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 21 29 56 83 3 10 5 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3438 ordered_query1999 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    29 21 56 119 3 9 5 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3446 ordered_query1463 mixed_map119 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 21 29 51 119 3 13 4 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3773 ordered_query1994 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0238 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56
    29 21 51 83 3 13 3 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3781 ordered_query1458 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0237 (by decide +kernel) )) scalar063_02)

theorem coefficient_2147_1249 :
    rowColumnCheck integerGrams directData pair2147 1249 = true :=
  row_decoded_column integerGrams directData pair2147 pair1249 1249 pair_query1249.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2147 pair1249 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2147
    pair1249 51 56 22 28 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2147.permutations pair_query1249.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2147 pair1249 2147 1249 36 2 6 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2147 pair_query1249 holo_map036
    holo_dim2 holo_nums2 entry_holo2_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 22 28 56 87 3 9 5 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3439 ordered_query1932 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 28 22 56 115 3 10 5 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3445 ordered_query1530 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0185
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 22 28 51 115 3 13 3 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3774 ordered_query1927
    mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 28 22 51 87 3 13 4 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3780 ordered_query1525 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0238 (by decide +kernel) )) scalar063_01)

theorem coefficient_2147_1932 :
    rowColumnCheck integerGrams directData pair2147 1932 = true :=
  row_decoded_column integerGrams directData pair2147 pair1932 1932 pair_query1932.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2147 pair1932 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2147 pair1932 51 56 41 46 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2147.permutations
    pair_query1932.permutations (row_hnum_of_cached_queries integerGrams directData pair2147 pair1932 2147 1932 36 2 6 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2147
    pair_query1932 holo_map036 holo_dim2 holo_nums2 entry_holo2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 41 46 56 16 1 24 39 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3458 ordered_query3138 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0999 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 46 41 56 52 3 14 16 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3463 ordered_query2803
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 41 46 51 52 3 15 17 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3793 ordered_query3133 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 46 41 51 16 1 29 34 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query3798 ordered_query2798 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1194 (by decide +kernel) )) scalar063_00)

theorem coefficient_2147_2147 :
    rowColumnCheck integerGrams directData pair2147 2147 = true :=
  row_decoded_column integerGrams directData pair2147 pair2147 2147 pair_query2147.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2147 pair2147 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2147
    pair2147 51 56 51 56 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query2147.permutations pair_query2147.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2147 pair2147 2147 2147 36 2 6 6 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query2147 pair_query2147 holo_map036
    holo_dim2 holo_nums2 entry_holo2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 51 56 56 0 0 51 56 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query3468 ordered_query3808 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3473 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 56
    51 56 36 2 6 6 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3473 ordered_query3473 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 51 56 51 36 2 15 15 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query3803 ordered_query3803 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0435 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 56 56 51 51 0 0 56 51 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3808 ordered_query3468 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3803 (by decide +kernel) )) scalar063_06)

theorem coefficient_2147_2262 :
    rowColumnCheck integerGrams directData pair2147 2262 = true :=
  row_decoded_column integerGrams directData pair2147 pair2262 2262 pair_query2262.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2147 pair2262 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2147 pair2262 51 56 61 66 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2147.permutations
    pair_query2262.permutations (row_hnum_of_cached_queries integerGrams directData pair2147 pair2262 2147 2262 36 2 6 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2147
    pair_query2262 holo_map036 holo_dim2 holo_nums2 entry_holo2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 61 66 56 1 1 24 39 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query3478 ordered_query4478 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0999 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 66 61 56 37 3 14 16 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3483 ordered_query4143 First066Data.first066_mixed_map037
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 61 66 51 37 3 15 17 18 1 1 (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3813 ordered_query4473 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 56 66 61 51 1 1 29 34 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3818 ordered_query4138
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1194 (by decide +kernel) )) scalar063_00)

theorem coefficient_2148_0041 :
    rowColumnCheck integerGrams directData pair2148 41 = true :=
  row_decoded_column integerGrams directData pair2148 pair0041 41 pair_query0041.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2148 pair0041 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2148 pair0041 51 57 0 41 0 0 0 0 0 pair_query2148.permutations pair_query0041.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2148 pair0041 2148 41 5 2 11 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2148 pair_query0041 holo_map005 holo_dim2 holo_nums2 entry_holo2_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 0 41
    57 21 2 17 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3417 ordered_query2804 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0497 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 41 0 57 16 1 24 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3458 ordered_query0057 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0960 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 0 41 51 16 1 10 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3819 ordered_query2798
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0434 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 41 0 51 21 2 24 0 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3860 ordered_query0051 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0672 (by decide +kernel) )) scalar065_10)

theorem coefficient_2148_0295 :
    rowColumnCheck integerGrams directData pair2148 295 = true :=
  row_decoded_column integerGrams directData pair2148 pair0295 295 pair_query0295.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2148 pair0295 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2148 pair0295 51 57 4 37 0 0 0 0 0 pair_query2148.permutations pair_query0295.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2148 pair0295 2148 295 5 2 11 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2148 pair_query0295 holo_map005 holo_dim2 holo_nums2 entry_holo2_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 4
    37 57 17 1 14 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3421 ordered_query2536 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0580 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 37 4 57 20 2 21 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3454 ordered_query0325 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0589 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 4 37 51 20 2 10 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3823 ordered_query2530
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 37 4 51 17 1 30 4 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3856 ordered_query0319 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1204 (by decide +kernel) )) scalar065_10)

theorem coefficient_2148_0358 :
    rowColumnCheck integerGrams directData pair2148 358 = true :=
  row_decoded_column integerGrams directData pair2148 pair0358 358 pair_query0358.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2148 pair0358 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2148 pair0358 51 57 5 38 0 0 0 0 0 pair_query2148.permutations pair_query0358.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2148 pair0358 2148 358 5 2 11 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2148 pair_query0358 holo_map005 holo_dim2 holo_nums2 entry_holo2_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 5
    38 57 25 2 11 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3422 ordered_query2603 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0329 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 38 5 57 28 3 15 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3455 ordered_query0392 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 5 38 51 28 3 7 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3824 ordered_query2597 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 38 5 51 25 2 24 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3857 ordered_query0386 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0674 (by decide +kernel) )) scalar065_10)

theorem coefficient_2148_0420 :
    rowColumnCheck integerGrams directData pair2148 420 = true :=
  row_decoded_column integerGrams directData pair2148 pair0420 420 pair_query0420.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2148 pair0420 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2148 pair0420 51 57 6 39 0 0 0 0 0 pair_query2148.permutations pair_query0420.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2148 pair0420 2148 420 5 2 11 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2148 pair_query0420 holo_map005 holo_dim2 holo_nums2 entry_holo2_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 6
    39 57 153 2 11 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3423 ordered_query2670 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0329 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 39 6 57 156 3 15 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3456 ordered_query0459 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 6 39 51 156 3 7 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3825 ordered_query2664 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 39 6 51 153 2 24 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3858 ordered_query0453 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0674 (by decide +kernel) )) scalar065_10)

theorem coefficient_2148_0481 :
    rowColumnCheck integerGrams directData pair2148 481 = true :=
  row_decoded_column integerGrams directData pair2148 pair0481 481 pair_query0481.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2148 pair0481 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2148 pair0481 51 57 7 40 0 0 0 0 0 pair_query2148.permutations pair_query0481.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2148 pair0481 2148 481 5 2 11 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2148 pair_query0481 holo_map005 holo_dim2 holo_nums2 entry_holo2_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 7
    40 57 145 2 11 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3424 ordered_query2737 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0329 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 40 7 57 148 3 15 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3457 ordered_query0526 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 7 40 51 148 3 7 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3826 ordered_query2731 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 40 7 51 145 2 24 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3859 ordered_query0520 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0674 (by decide +kernel) )) scalar065_10)

theorem coefficient_2148_0543 :
    rowColumnCheck integerGrams directData pair2148 543 = true :=
  row_decoded_column integerGrams directData pair2148 pair0543 543 pair_query0543.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2148 pair0543 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2148 pair0543 51 57 8 43 181455657647865285794310501300 (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165) pair_query2148.permutations
    pair_query0543.permutations (row_hnum_of_cached_queries integerGrams directData pair2148 pair0543 2148 543 5 2 11 8 14 1 1 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query2148
    pair_query0543 holo_map005 holo_dim2 holo_nums2 entry_holo2_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 8 43 57 81 2 19 21 28 (-1) (-1) (-34242231940427512342629963675)
    (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query3425 ordered_query2938 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0553 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 43 8 57 84 2 22 1 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query3460 ordered_query0593
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0617 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 8 43 51 84 2 10 27 28 1 1
    (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query3827 ordered_query2932 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 43 8 51 81 2 24 8 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query3862
    ordered_query0587 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0680 (by decide +kernel) )) scalar056_03)

theorem coefficient_2148_0768 :
    rowColumnCheck integerGrams directData pair2148 768 = true :=
  row_decoded_column integerGrams directData pair2148 pair0768 768 pair_query0768.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2148 pair0768 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2148
    pair0768 51 57 12 42 (-181455657647865285794310501300) 34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165 pair_query2148.permutations pair_query0768.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2148 pair0768 2148 768 5 2 11 9 14 1 1 (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query2148 pair_query0768 holo_map005
    holo_dim2 holo_nums2 entry_holo2_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 12 42 57 85 2 18 21 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
    ordered_query3429 ordered_query2871 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0525 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 42 12 57 80 2 23 1 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query3459 ordered_query0861 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0645 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 12 42 51 80 2 10 26 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query3831
    ordered_query2865 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 42 12 51 85 2 24 9 28
    (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query3861 ordered_query0855 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0681
    (by decide +kernel) )) scalar056_08)

theorem coefficient_2148_1174 :
    rowColumnCheck integerGrams directData pair2148 1174 = true :=
  row_decoded_column integerGrams directData pair2148 pair1174 1174 pair_query1174.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2148 pair1174 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2148 pair1174 51 57 20 44 0 0 0 0 0 pair_query2148.permutations pair_query1174.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2148 pair1174 2148 1174 5 2 11 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2148 pair_query1174 holo_map005 holo_dim2 holo_nums2 entry_holo2_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 20
    44 57 19 2 14 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3437 ordered_query3005 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0413 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 44 20 57 22 3 14 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3461 ordered_query1397 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 20 44 51 22 3 7 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3839 ordered_query2999
    First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 44 20 51 19 2 24 5 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3863 ordered_query1391 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0677 (by decide +kernel) )) scalar065_10)

theorem coefficient_2148_1476 :
    rowColumnCheck integerGrams directData pair2148 1476 = true :=
  row_decoded_column integerGrams directData pair2148 pair1476 1476 pair_query1476.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2148 pair1476 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2148 pair1476 51 57 27 45 0 0 0 0 0 pair_query2148.permutations pair_query1476.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2148 pair1476 2148 1476 5 2 11 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2148 pair_query1476 holo_map005 holo_dim2 holo_nums2 entry_holo2_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 27
    45 57 51 2 14 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3444 ordered_query3072 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0413 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 45 27 57 54 3 14 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3462 ordered_query1866 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 27 45 51 54 3 7 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3846 ordered_query3066
    First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 45 27 51 51 2 24 5 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3864 ordered_query1860 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0677 (by decide +kernel) )) scalar065_10)

theorem coefficient_2148_1729 :
    rowColumnCheck integerGrams directData pair2148 1729 = true :=
  row_decoded_column integerGrams directData pair2148 pair1729 1729 pair_query1729.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2148 pair1729 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2148 pair1729 51 57 34 46 0 0 0 0 0 pair_query2148.permutations pair_query1729.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2148 pair1729 2148 1729 5 2 11 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2148 pair_query1729 holo_map005 holo_dim2 holo_nums2 entry_holo2_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 34
    46 57 49 2 14 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3451 ordered_query3139 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0413 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 46 34 57 52 3 14 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3463 ordered_query2335 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 34 46 51 52 3 7 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3853 ordered_query3133
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 46 34 51 49 2 24 5 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3865 ordered_query2329 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0677 (by decide +kernel) )) scalar065_10)

theorem coefficient_2148_2082 :
    rowColumnCheck integerGrams directData pair2148 2082 = true :=
  row_decoded_column integerGrams directData pair2148 pair2082 2082 pair_query2082.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2148 pair2082 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2148 pair2082 51 57 47 61 (-184442809528552495319483134050) 56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365 pair_query2148.permutations
    pair_query2082.permutations (row_hnum_of_cached_queries integerGrams directData pair2148 pair2082 2148 2082 5 2 11 10 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query2148
    pair_query2082 holo_map005 holo_dim2 holo_nums2 entry_holo2_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 47 61 57 4 1 18 19 40 1 1 56544334180757666293273558335 56544334180757666293273558335
    IntegerQuarticData.mixed1 ordered_query3464 ordered_query4144 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0739 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    61 47 57 1 1 24 20 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3478 ordered_query3206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0980 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 47 61 51 1 1 30 34 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query3866 ordered_query4138 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1234 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 57 61 47 51 4 1 9 8 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query3880 ordered_query3200 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0368 (by decide +kernel) )) scalar056_09)

theorem coefficient_2148_2148 :
    rowColumnCheck integerGrams directData pair2148 2148 = true :=
  row_decoded_column integerGrams directData pair2148 pair2148 2148 pair_query2148.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2148 pair2148 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2148 pair2148 51 57 51 57 189990869593946265238772052675 (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980) pair_query2148.permutations
    pair_query2148.permutations (row_hnum_of_cached_queries integerGrams directData pair2148 pair2148 2148 2148 5 2 11 11 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query2148
    pair_query2148 holo_map005 holo_dim2 holo_nums2 entry_holo2_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 51 57 57 0 0 51 57 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query3468 ordered_query3876 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3474 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 57 51 57 5 2 21 21 28 1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query3474 ordered_query3474 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0609 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 51 57 51 5 2 24 24 28 1 1 63739462047788371925818057320 63739462047788371925818057320
    IntegerQuarticData.mixed2 ordered_query3870 ordered_query3870 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0696 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57
    57 51 51 0 0 57 51 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query3876 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3870 (by decide +kernel) )) scalar056_14)

theorem coefficient_2148_2169 :
    rowColumnCheck integerGrams directData pair2148 2169 = true :=
  row_decoded_column integerGrams directData pair2148 pair2169 2169 pair_query2169.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2148 pair2169 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2148 pair2169 51 57 52 63 0 0 0 0 0 pair_query2148.permutations pair_query2169.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2148 pair2169 2148 2169 5 2 11 12 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2148 pair_query2169 holo_map005 holo_dim2 holo_nums2 entry_holo2_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    52 63 57 64 1 38 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3469 ordered_query4278 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1539 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 63 52 57 69 2 22 21 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3480 ordered_query3541 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0637 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 52 63 51 69 2 24 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3871 ordered_query4272 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0699 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 63 52 51 64 1 9 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3882 ordered_query3535 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0388 (by decide +kernel) )) scalar065_10)

theorem coefficient_2148_2182 :
    rowColumnCheck integerGrams directData pair2148 2182 = true :=
  row_decoded_column integerGrams directData pair2148 pair2182 2182 pair_query2182.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2148 pair2182 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2148 pair2182 51 57 53 62 0 0 0 0 0 pair_query2148.permutations pair_query2182.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2148 pair2182 2148 2182 5 2 11 13 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2148 pair_query2182 holo_map005 holo_dim2 holo_nums2 entry_holo2_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    53 62 57 68 1 28 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3470 ordered_query4211 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1139 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 62 53 57 65 2 23 21 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3479 ordered_query3608 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0665 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 53 62 51 65 2 24 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3872 ordered_query4205 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0698 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 62 53 51 68 1 9 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3881 ordered_query3602 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0398 (by decide +kernel) )) scalar065_10)

theorem coefficient_2149_0107 :
    rowColumnCheck integerGrams directData pair2149 107 = true :=
  row_decoded_column integerGrams directData pair2149 pair0107 107 pair_query0107.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2149 pair0107 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2149 pair0107 51 58 1 41 0 0 0 0 0 pair_query2149.permutations pair_query0107.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2149 pair0107 2149 107 13 3 8 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2149 pair_query0107 holo_map013 holo_dim3 holo_nums3 entry_holo3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 1 41
    58 29 3 11 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3418 ordered_query2805 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0213 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 41 1 58 16 1 24 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3458 ordered_query0125 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0961 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 1 41 51 16 1 11 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3887 ordered_query2798
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0474 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 41 1 51 29 3 16 0 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3927 ordered_query0118 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0288 (by decide +kernel) )) scalar065_10)

theorem coefficient_2149_0296 :
    rowColumnCheck integerGrams directData pair2149 296 = true :=
  row_decoded_column integerGrams directData pair2149 pair0296 296 pair_query0296.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2149 pair0296 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2149 pair0296 51 58 4 38 0 0 0 0 0 pair_query2149.permutations pair_query0296.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2149 pair0296 2149 296 13 3 8 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2149 pair_query0296 holo_map013 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 4 38
    58 17 1 14 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3421 ordered_query2604 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0581 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 38 4 58 28 3 15 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3455 ordered_query0326 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 4 38 51 28 3 8 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3890 ordered_query2597 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 38 4 51 17 1 31 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3924 ordered_query0319
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1244 (by decide +kernel) )) scalar065_10)

theorem coefficient_2149_0357 :
    rowColumnCheck integerGrams directData pair2149 357 = true :=
  row_decoded_column integerGrams directData pair2149 pair0357 357 pair_query0357.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2149 pair0357 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2149 pair0357 51 58 5 37 0 0 0 0 0 pair_query2149.permutations pair_query0357.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2149 pair0357 2149 357 13 3 8 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2149 pair_query0357 holo_map013 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 5 37
    58 25 2 11 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3422 ordered_query2537 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0328 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 37 5 58 20 2 21 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3454 ordered_query0393 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0590 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 5 37 51 20 2 11 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3891 ordered_query2530
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0332 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 37 5 51 25 2 25 2 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3923 ordered_query0386 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0702 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
