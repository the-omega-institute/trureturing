/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First058/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First058/ColumnBatches/Batch001.coefficient_2235_0795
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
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

theorem coefficient_2235_0795 :
    rowColumnCheck integerGrams directData pair2235 795 = true :=
  row_decoded_column integerGrams directData pair2235 pair0795 795 pair_query0795.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2235 pair0795 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2235 pair0795 58 60 13 15 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2235.permutations
    pair_query0795.permutations (row_hnum_of_cached_queries integerGrams directData pair2235 pair0795 2235 795 136 1 19 13 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query2235 pair_query0795 holo_map136 holo_dim1 holo_nums1 entry_holo1_0393 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 13 15 60 80 2 11 4 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3899 ordered_query1065 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0312 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 15 13 60 216 3 9 3 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3901 ordered_query0931 mixed_map216
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 13 15 58 216 3 10 4 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4033 ordered_query1063 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0184 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 60 15 13 58 80 2 13 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4035 ordered_query0929
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0366 (by decide +kernel) )) scalar065_12)

theorem coefficient_2235_0954 :
    rowColumnCheck integerGrams directData pair2235 954 = true :=
  row_decoded_column integerGrams directData pair2235 pair0954 954 pair_query0954.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2235 pair0954 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2235 pair0954 58 60 16 18 0 0 0 0 0 pair_query2235.permutations pair_query0954.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2235 pair0954 2235 954 136 1 19 4 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2235 pair_query0954 holo_map136 holo_dim1 holo_nums1 entry_holo1_0384 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    58 16 18 60 26 3 8 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3902 ordered_query1266 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0147 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 18 16 60 146 3 10 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3904 ordered_query1132 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 16 18 58 146 3 8 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4036 ordered_query1264
    First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 18 16 58 26 3 10 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4038 ordered_query1130 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0181 (by decide +kernel) )) scalar065_10)

theorem coefficient_2235_1005 :
    rowColumnCheck integerGrams directData pair2235 1005 = true :=
  row_decoded_column integerGrams directData pair2235 pair1005 1005 pair_query1005.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2235 pair1005 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2235 pair1005 58 60 17 19 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2235.permutations
    pair_query1005.permutations (row_hnum_of_cached_queries integerGrams directData pair2235 pair1005 2235 1005 136 1 19 14 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query2235 pair_query1005 holo_map136 holo_dim1 holo_nums1 entry_holo1_0394 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 17 19 60 18 2 11 4 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3903 ordered_query1333 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0312 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 19 17 60 154 3 9 3 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3905 ordered_query1199
    First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 17 19 58 154 3 10 4 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4037 ordered_query1331 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 19 17 58 18 2 13 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4039
    ordered_query1197 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0366 (by decide +kernel) )) scalar065_12)

theorem coefficient_2235_1290 :
    rowColumnCheck integerGrams directData pair2235 1290 = true :=
  row_decoded_column integerGrams directData pair2235 pair1290 1290 pair_query1290.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2235 pair1290 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2235 pair1290 58 60 23 25 0 0 0 0 0 pair_query2235.permutations pair_query1290.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2235 pair1290 2235 1290 136 1 19 5 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2235 pair_query1290 holo_map136 holo_dim1 holo_nums1 entry_holo1_0385 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    58 23 25 60 58 3 8 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3909 ordered_query1735 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0147 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 25 23 60 178 3 10 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3911 ordered_query1601 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 23 25 58 178 3 8 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4043 ordered_query1733
    First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 25 23 58 58 3 10 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4045 ordered_query1599 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0181 (by decide +kernel) )) scalar065_10)

theorem coefficient_2235_1334 :
    rowColumnCheck integerGrams directData pair2235 1334 = true :=
  row_decoded_column integerGrams directData pair2235 pair1334 1334 pair_query1334.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2235 pair1334 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2235 pair1334 58 60 24 26 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2235.permutations
    pair_query1334.permutations (row_hnum_of_cached_queries integerGrams directData pair2235 pair1334 2235 1334 136 1 19 15 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query2235 pair_query1334 holo_map136 holo_dim1 holo_nums1 entry_holo1_0395 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 24 26 60 50 2 11 4 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3910 ordered_query1802 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0312 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 26 24 60 186 3 9 3 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3912 ordered_query1668
    First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 24 26 58 186 3 10 4 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4044 ordered_query1800 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 26 24 58 50 2 13 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4046
    ordered_query1666 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0366 (by decide +kernel) )) scalar065_12)

theorem coefficient_2235_1577 :
    rowColumnCheck integerGrams directData pair2235 1577 = true :=
  row_decoded_column integerGrams directData pair2235 pair1577 1577 pair_query1577.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2235 pair1577 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2235 pair1577 58 60 30 32 0 0 0 0 0 pair_query2235.permutations pair_query1577.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2235 pair1577 2235 1577 136 1 19 6 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2235 pair_query1577 holo_map136 holo_dim1 holo_nums1 entry_holo1_0386 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    58 30 32 60 56 3 8 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3916 ordered_query2204 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0147 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 32 30 60 176 3 10 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3918 ordered_query2070 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 30 32 58 176 3 8 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4050 ordered_query2202
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 32 30 58 56 3 10 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4052 ordered_query2068 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0181 (by decide +kernel) )) scalar065_10)

theorem coefficient_2235_1614 :
    rowColumnCheck integerGrams directData pair2235 1614 = true :=
  row_decoded_column integerGrams directData pair2235 pair1614 1614 pair_query1614.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2235 pair1614 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2235 pair1614 58 60 31 33 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2235.permutations
    pair_query1614.permutations (row_hnum_of_cached_queries integerGrams directData pair2235 pair1614 2235 1614 136 1 19 16 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query2235 pair_query1614 holo_map136 holo_dim1 holo_nums1 entry_holo1_0396 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 31 33 60 48 2 11 4 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3917 ordered_query2271 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0312 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 33 31 60 184 3 9 3 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3919 ordered_query2137
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 31 33 58 184 3 10 4 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4051 ordered_query2269 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 33 31 58 48 2 13 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4053
    ordered_query2135 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0366 (by decide +kernel) )) scalar065_12)

theorem coefficient_2235_1815 :
    rowColumnCheck integerGrams directData pair2235 1815 = true :=
  row_decoded_column integerGrams directData pair2235 pair1815 1815 pair_query1815.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2235 pair1815 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2235 pair1815 58 60 37 39 0 0 0 0 0 pair_query2235.permutations pair_query1815.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2235 pair1815 2235 1815 136 1 19 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2235 pair_query1815 holo_map136 holo_dim1 holo_nums1 entry_holo1_0387 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    58 37 39 60 25 2 25 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3923 ordered_query2673 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0722 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 39 37 60 145 2 27 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3925 ordered_query2539 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0776 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 37 39 58 145 2 25 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4057 ordered_query2671 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0722 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 39 37 58 25 2 27 20 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query4059 ordered_query2537 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0776 (by decide +kernel) )) scalar065_10)

theorem coefficient_2235_1845 :
    rowColumnCheck integerGrams directData pair2235 1845 = true :=
  row_decoded_column integerGrams directData pair2235 pair1845 1845 pair_query1845.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2235 pair1845 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2235 pair1845 58 60 38 40 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query2235.permutations
    pair_query1845.permutations (row_hnum_of_cached_queries integerGrams directData pair2235 pair1845 2235 1845 136 1 19 17 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query2235
    pair_query1845 holo_map136 holo_dim1 holo_nums1 entry_holo1_0397 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 38 40 60 17 1 31 23 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query3924 ordered_query2740 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1263 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 40 38 60 153 2 26 22 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query3926 ordered_query2606 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0750 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 38 40 58 153 2 27 23 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query4058 ordered_query2738 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0779 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60
    40 38 58 17 1 33 21 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query4060 ordered_query2604 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1341 (by decide +kernel) )) scalar065_13)

theorem coefficient_2235_2070 :
    rowColumnCheck integerGrams directData pair2235 2070 = true :=
  row_decoded_column integerGrams directData pair2235 pair2070 2070 pair_query2070.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2235 pair2070 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2235 pair2070 58 60 47 49 0 0 0 0 0 pair_query2235.permutations pair_query2070.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2235 pair2070 2235 2070 136 1 19 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2235 pair_query2070 holo_map136 holo_dim1 holo_nums1 entry_holo1_0388 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    58 47 49 60 9 2 25 22 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3933 ordered_query3343 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0722 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 49 47 60 129 2 27 20 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3935 ordered_query3209 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0776 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 47 49 58 129 2 25 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4067 ordered_query3341 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0722 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 49 47 58 9 2 27 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4069
    ordered_query3207 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0776 (by decide +kernel) )) scalar065_10)

theorem coefficient_2235_2090 :
    rowColumnCheck integerGrams directData pair2235 2090 = true :=
  row_decoded_column integerGrams directData pair2235 pair2090 2090 pair_query2090.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2235 pair2090 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2235 pair2090 58 60 48 50 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query2235.permutations
    pair_query2090.permutations (row_hnum_of_cached_queries integerGrams directData pair2235 pair2090 2235 2090 136 1 19 18 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query2235
    pair_query2090 holo_map136 holo_dim1 holo_nums1 entry_holo1_0398 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 48 50 60 1 1 31 23 40 1 1 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query3934 ordered_query3410 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1263 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 50 48 60 137 2 26 22 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query3936 ordered_query3276 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0750 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 48 50 58 137 2 27 23 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query4068 ordered_query3408 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0779 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60
    50 48 58 1 1 33 21 40 1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query4070 ordered_query3274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1341 (by decide +kernel) )) scalar065_13)

theorem coefficient_2235_2225 :
    rowColumnCheck integerGrams directData pair2235 2225 = true :=
  row_decoded_column integerGrams directData pair2235 pair2225 2225 pair_query2225.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2235 pair2225 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2235 pair2225 58 60 57 59 0 0 0 0 0 pair_query2235.permutations pair_query2225.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2235 pair2225 2235 2225 136 1 19 9 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2235 pair_query2225 holo_map136 holo_dim1 holo_nums1 entry_holo1_0389 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    58 57 59 60 8 1 19 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3943 ordered_query4013 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0789 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 59 57 60 128 1 39 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3945 ordered_query3879 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1569 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 57 59 58 128 1 19 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4077 ordered_query4011 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0789 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 59 57 58 8 1 39 9 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4079
    ordered_query3877 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1569 (by decide +kernel) )) scalar065_10)

theorem coefficient_2235_2235 :
    rowColumnCheck integerGrams directData pair2235 2235 = true :=
  row_decoded_column integerGrams directData pair2235 pair2235 2235 pair_query2235.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2235 pair2235 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2235
    pair2235 58 60 58 60 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query2235.permutations pair_query2235.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2235 pair2235 2235 2235 136 1 19 19 20 (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query2235 pair_query2235 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0399 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 58 60 60 0 0 58 60 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query3944 ordered_query4080 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3946 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 60
    58 60 136 1 29 29 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query3946 ordered_query3946 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 58 60 58 136 1 39 39 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query4078
    ordered_query4078 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1599 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 60 58 58 0 0 60 58 67 1 1
    21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query4080 ordered_query3944 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4078 (by decide +kernel) )) scalar065_14)

theorem coefficient_2236_0005 :
    rowColumnCheck integerGrams directData pair2236 5 = true :=
  row_decoded_column integerGrams directData pair2236 pair0005 5 pair_query0005.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2236 pair0005 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2236 pair0005 58 61 0 5 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query2236.permutations
    pair_query0005.permutations (row_hnum_of_cached_queries integerGrams directData pair2236 pair0005 2236 5 12 2 7 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query2236
    pair_query0005 holo_map012 holo_dim2 holo_nums2 entry_holo2_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 0 5 61 24 2 17 2 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3886 ordered_query0396 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0478 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 5 0 61 20 2 11 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3891 ordered_query0061 First066Data.first066_mixed_map020
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0308 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 0 5 58 20 2 17 2 28 1 1 (-3077298693035345688689974194)
    (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query4087 ordered_query0393 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0478 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 61 5 0 58 24 2 11 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query4092 ordered_query0058
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0308 (by decide +kernel) )) scalar063_04)

theorem coefficient_2236_0070 :
    rowColumnCheck integerGrams directData pair2236 70 = true :=
  row_decoded_column integerGrams directData pair2236 pair0070 70 pair_query0070.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2236 pair0070 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2236 pair0070 58 61 1 4 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query2236.permutations
    pair_query0070.permutations (row_hnum_of_cached_queries integerGrams directData pair2236 pair0070 2236 70 12 2 7 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query2236
    pair_query0070 holo_map012 holo_dim2 holo_nums2 entry_holo2_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 1 4 61 16 1 11 4 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query3887 ordered_query0329 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0444 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 4 1 61 28 3 8 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3890 ordered_query0128 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 1 4 58 28 3 11 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query4088 ordered_query0326 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61
    4 1 58 16 1 14 1 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query4091 ordered_query0125 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0561 (by decide +kernel) )) scalar063_03)

theorem coefficient_2236_0138 :
    rowColumnCheck integerGrams directData pair2236 138 = true :=
  row_decoded_column integerGrams directData pair2236 pair0138 138 pair_query0138.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2236 pair0138 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2236 pair0138 58 61 2 7 0 0 0 0 0 pair_query2236.permutations pair_query0138.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2236 pair0138 2236 138 12 2 7 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2236 pair_query0138 holo_map012 holo_dim2 holo_nums2 entry_holo2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 2 7
    61 144 2 19 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3888 ordered_query0530 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0534 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 7 2 61 156 3 9 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3893 ordered_query0195 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 2 7 58 156 3 11 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4089 ordered_query0527 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 7 2 58 144 2 11 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4094 ordered_query0192
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0316 (by decide +kernel) )) scalar065_10)

theorem coefficient_2236_0201 :
    rowColumnCheck integerGrams directData pair2236 201 = true :=
  row_decoded_column integerGrams directData pair2236 pair0201 201 pair_query0201.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2236 pair0201 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2236 pair0201 58 61 3 6 0 0 0 0 0 pair_query2236.permutations pair_query0201.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2236 pair0201 2236 201 12 2 7 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2236 pair_query0201 holo_map012 holo_dim2 holo_nums2 entry_holo2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 3 6
    61 152 2 18 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3889 ordered_query0463 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0506 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 6 3 61 148 3 10 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3892 ordered_query0262 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 3 6 58 148 3 11 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4090 ordered_query0460 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 6 3 58 152 2 11 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4093 ordered_query0259
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0317 (by decide +kernel) )) scalar065_10)

theorem coefficient_2236_0513 :
    rowColumnCheck integerGrams directData pair2236 513 = true :=
  row_decoded_column integerGrams directData pair2236 pair0513 513 pair_query0513.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2236 pair0513 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2236 pair0513 58 61 8 13 0 0 0 0 0 pair_query2236.permutations pair_query0513.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2236 pair0513 2236 513 12 2 7 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2236 pair_query0513 holo_map012 holo_dim2 holo_nums2 entry_holo2_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 8
    13 61 92 3 8 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3894 ordered_query0932 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0150 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 13 8 61 80 2 11 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3899 ordered_query0597 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 8 13 58 80 2 19 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4095 ordered_query0929
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0534 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 13 8 58 92 3 12 1 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4100 ordered_query0594 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_2236_0570 :
    rowColumnCheck integerGrams directData pair2236 570 = true :=
  row_decoded_column integerGrams directData pair2236 pair0570 570 pair_query0570.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2236 pair0570 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2236 pair0570 58 61 9 12 0 0 0 0 0 pair_query2236.permutations pair_query0570.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2236 pair0570 2236 570 12 2 7 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2236 pair_query0570 holo_map012 holo_dim2 holo_nums2 entry_holo2_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 9
    12 61 84 2 11 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3895 ordered_query0865 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0317 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 12 9 61 88 3 8 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3898 ordered_query0664 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 9 12 58 88 3 13 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4096 ordered_query0862 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 12 9 58 84 2 18 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4099 ordered_query0661
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0506 (by decide +kernel) )) scalar065_10)

theorem coefficient_2236_0630 :
    rowColumnCheck integerGrams directData pair2236 630 = true :=
  row_decoded_column integerGrams directData pair2236 pair0630 630 pair_query0630.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2236 pair0630 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2236 pair0630 58 61 10 15 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2236.permutations
    pair_query0630.permutations (row_hnum_of_cached_queries integerGrams directData pair2236 pair0630 2236 630 12 2 7 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2236
    pair_query0630 holo_map012 holo_dim2 holo_nums2 entry_holo2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 10 15 61 212 3 10 6 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3896 ordered_query1066 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0186 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 15 10 61 216 3 9 5 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3901 ordered_query0731 mixed_map216
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 10 15 58 216 3 13 4 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4097 ordered_query1063 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 61 15 10 58 212 3 12 3 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4102 ordered_query0728 mixed_map212
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0219 (by decide +kernel) )) scalar063_02)

theorem coefficient_2236_0685 :
    rowColumnCheck integerGrams directData pair2236 685 = true :=
  row_decoded_column integerGrams directData pair2236 pair0685 685 pair_query0685.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2236 pair0685 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2236
    pair0685 58 61 11 14 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2236.permutations pair_query0685.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2236 pair0685 2236 685 12 2 7 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2236 pair_query0685 holo_map012 holo_dim2
    holo_nums2 entry_holo2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 11 14 61 220 3 9 6 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3897 ordered_query0999 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 14 11 61 208 3 10 5 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3900 ordered_query0798 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0185
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 11 14 58 208 3 13 3 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4098 ordered_query0996
    mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 14 11 58 220 3 12 4 18 (-1) (-1)
    11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4101 ordered_query0795 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0220
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2236_1006 :
    rowColumnCheck integerGrams directData pair2236 1006 = true :=
  row_decoded_column integerGrams directData pair2236 pair1006 1006 pair_query1006.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2236 pair1006 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2236 pair1006 58 61 17 20 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2236.permutations
    pair_query1006.permutations (row_hnum_of_cached_queries integerGrams directData pair2236 pair1006 2236 1006 12 2 7 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2236
    pair_query1006 holo_map012 holo_dim2 holo_nums2 entry_holo2_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 17 20 61 18 2 11 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3903 ordered_query1401 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0313 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 20 17 61 30 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3906 ordered_query1200 mixed_map030 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 17 20 58 30 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query4104 ordered_query1398 mixed_map030 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61
    20 17 58 18 2 14 2 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4107 ordered_query1197 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0394 (by decide +kernel) )) scalar063_05)

theorem coefficient_2236_1335 :
    rowColumnCheck integerGrams directData pair2236 1335 = true :=
  row_decoded_column integerGrams directData pair2236 pair1335 1335 pair_query1335.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2236 pair1335 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2236 pair1335 58 61 24 27 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2236.permutations
    pair_query1335.permutations (row_hnum_of_cached_queries integerGrams directData pair2236 pair1335 2236 1335 12 2 7 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2236
    pair_query1335 holo_map012 holo_dim2 holo_nums2 entry_holo2_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 24 27 61 50 2 11 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3910 ordered_query1870 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0313 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 27 24 61 62 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3913 ordered_query1669 mixed_map062 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 24 27 58 62 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query4111 ordered_query1867 mixed_map062 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61
    27 24 58 50 2 14 2 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4114 ordered_query1666 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0394 (by decide +kernel) )) scalar063_05)

theorem coefficient_2236_1615 :
    rowColumnCheck integerGrams directData pair2236 1615 = true :=
  row_decoded_column integerGrams directData pair2236 pair1615 1615 pair_query1615.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2236 pair1615 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2236 pair1615 58 61 31 34 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2236.permutations
    pair_query1615.permutations (row_hnum_of_cached_queries integerGrams directData pair2236 pair1615 2236 1615 12 2 7 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2236
    pair_query1615 holo_map012 holo_dim2 holo_nums2 entry_holo2_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 31 34 61 48 2 11 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3917 ordered_query2339 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0313 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 34 31 61 60 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3920 ordered_query2138 First066Data.first066_mixed_map060
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 31 34 58 60 4 4 2 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4118 ordered_query2336 First066Data.first066_mixed_map060 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 61 34 31 58 48 2 14 2 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4121 ordered_query2135
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0394 (by decide +kernel) )) scalar063_05)

theorem coefficient_2236_1846 :
    rowColumnCheck integerGrams directData pair2236 1846 = true :=
  row_decoded_column integerGrams directData pair2236 pair1846 1846 pair_query1846.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2236 pair1846 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2236 pair1846 58 61 38 41 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2236.permutations
    pair_query1846.permutations (row_hnum_of_cached_queries integerGrams directData pair2236 pair1846 2236 1846 12 2 7 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2236
    pair_query1846 holo_map012 holo_dim2 holo_nums2 entry_holo2_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 38 41 61 17 1 31 24 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3924 ordered_query2808 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1264 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 41 38 61 29 3 16 14 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3927 ordered_query2607 mixed_map029
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 38 41 58 29 3 17 15 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query4125 ordered_query2805 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0321 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 61 41 38 58 17 1 34 21 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4128 ordered_query2604
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1381 (by decide +kernel) )) scalar063_00)

theorem coefficient_2236_2091 :
    rowColumnCheck integerGrams directData pair2236 2091 = true :=
  row_decoded_column integerGrams directData pair2236 pair2091 2091 pair_query2091.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2236 pair2091 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2236 pair2091 58 61 48 51 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2236.permutations
    pair_query2091.permutations (row_hnum_of_cached_queries integerGrams directData pair2236 pair2091 2236 2091 12 2 7 6 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2236
    pair_query2091 holo_map012 holo_dim2 holo_nums2 entry_holo2_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 48 51 61 1 1 31 24 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query3934 ordered_query3478 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1264 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 51 48 61 13 3 16 14 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3937 ordered_query3277 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 48 51 58 13 3 17 15 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885)
    IntegerQuarticData.mixed3 ordered_query4135 ordered_query3475 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61
    51 48 58 1 1 34 21 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4138 ordered_query3274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1381 (by decide +kernel) )) scalar063_00)

theorem coefficient_2236_2236 :
    rowColumnCheck integerGrams directData pair2236 2236 = true :=
  row_decoded_column integerGrams directData pair2236 pair2236 2236 pair_query2236.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2236 pair2236 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2236
    pair2236 58 61 58 61 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query2236.permutations pair_query2236.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2236 pair2236 2236 2236 12 2 7 7 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query2236 pair_query2236 holo_map012
    holo_dim2 holo_nums2 entry_holo2_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 58 61 61 0 0 58 61 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query3944 ordered_query4148 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3947 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 61
    58 61 12 2 7 7 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3947 ordered_query3947 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0203 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 58 61 58 12 2 16 16 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query4145
    ordered_query4145 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0464 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 61 58 58 0 0 61 58 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query4148 ordered_query3944 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4145 (by decide +kernel) )) scalar063_06)

theorem coefficient_2237_0009 :
    rowColumnCheck integerGrams directData pair2237 9 = true :=
  row_decoded_column integerGrams directData pair2237 pair0009 9 pair_query0009.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2237 pair0009 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2237 pair0009 58 62 0 9 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query2237.permutations
    pair_query0009.permutations (row_hnum_of_cached_queries integerGrams directData pair2237 pair0009 2237 9 76 2 7 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query2237
    pair_query0009 holo_map076 holo_dim2 holo_nums2 entry_holo2_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 0 9 62 24 2 17 3 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3886 ordered_query0665 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0479 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 9 0 62 84 2 11 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3895 ordered_query0062 First066Data.first066_mixed_map084
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0308 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 0 9 58 84 2 17 2 28 1 1 (-3077298693035345688689974194)
    (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query4154 ordered_query0661 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0478 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 62 9 0 58 24 2 12 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query4163 ordered_query0058
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0336 (by decide +kernel) )) scalar063_04)

theorem coefficient_2237_0074 :
    rowColumnCheck integerGrams directData pair2237 74 = true :=
  row_decoded_column integerGrams directData pair2237 pair0074 74 pair_query0074.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2237 pair0074 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2237 pair0074 58 62 1 8 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query2237.permutations
    pair_query0074.permutations (row_hnum_of_cached_queries integerGrams directData pair2237 pair0074 2237 74 76 2 7 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query2237
    pair_query0074 holo_map076 holo_dim2 holo_nums2 entry_holo2_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 1 8 62 16 1 11 5 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query3887 ordered_query0598 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0445 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 8 1 62 92 3 8 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3894 ordered_query0129 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 1 8 58 92 3 11 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query4155 ordered_query0594 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62
    8 1 58 16 1 15 1 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query4162 ordered_query0125 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0601 (by decide +kernel) )) scalar063_03)

theorem coefficient_2237_0142 :
    rowColumnCheck integerGrams directData pair2237 142 = true :=
  row_decoded_column integerGrams directData pair2237 pair0142 142 pair_query0142.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2237 pair0142 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2237 pair0142 58 62 2 11 0 0 0 0 0 pair_query2237.permutations pair_query0142.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2237 pair0142 2237 142 76 2 7 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2237 pair_query0142 holo_map076 holo_dim2 holo_nums2 entry_holo2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 2
    11 62 144 2 19 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3888 ordered_query0799 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0535 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 11 2 62 220 3 9 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3897 ordered_query0196 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 2 11 58 220 3 11 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4156 ordered_query0795 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 11 2 58 144 2 12 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4165 ordered_query0192
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0344 (by decide +kernel) )) scalar065_10)

theorem coefficient_2237_0205 :
    rowColumnCheck integerGrams directData pair2237 205 = true :=
  row_decoded_column integerGrams directData pair2237 pair0205 205 pair_query0205.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2237 pair0205 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2237 pair0205 58 62 3 10 0 0 0 0 0 pair_query2237.permutations pair_query0205.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2237 pair0205 2237 205 76 2 7 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2237 pair_query0205 holo_map076 holo_dim2 holo_nums2 entry_holo2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 3
    10 62 152 2 18 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3889 ordered_query0732 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0507 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 10 3 62 212 3 10 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3896 ordered_query0263 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 3 10 58 212 3 11 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4157 ordered_query0728 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 10 3 58 152 2 12 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4164 ordered_query0259
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0345 (by decide +kernel) )) scalar065_10)

theorem coefficient_2237_0271 :
    rowColumnCheck integerGrams directData pair2237 271 = true :=
  row_decoded_column integerGrams directData pair2237 pair0271 271 pair_query0271.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2237 pair0271 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2237 pair0271 58 62 4 13 0 0 0 0 0 pair_query2237.permutations pair_query0271.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2237 pair0271 2237 271 76 2 7 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2237 pair_query0271 holo_map076 holo_dim2 holo_nums2 entry_holo2_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58
    4 13 62 28 3 8 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3890 ordered_query0933 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0150 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 13 4 62 80 2 11 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3899 ordered_query0330 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 4 13 58 80 2 18 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4158 ordered_query0929
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0506 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 13 4 58 28 3 12 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4167 ordered_query0326 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_2237_0332 :
    rowColumnCheck integerGrams directData pair2237 332 = true :=
  row_decoded_column integerGrams directData pair2237 pair0332 332 pair_query0332.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2237 pair0332 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2237 pair0332 58 62 5 12 0 0 0 0 0 pair_query2237.permutations pair_query0332.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2237 pair0332 2237 332 76 2 7 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2237 pair_query0332 holo_map076 holo_dim2 holo_nums2 entry_holo2_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58
    5 12 62 20 2 11 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3891 ordered_query0866 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0317 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 12 5 62 88 3 8 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3898 ordered_query0397 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 5 12 58 88 3 12 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4159 ordered_query0862 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0217 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 12 5 58 20 2 18 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4166 ordered_query0393
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0506 (by decide +kernel) )) scalar065_10)

theorem coefficient_2237_0396 :
    rowColumnCheck integerGrams directData pair2237 396 = true :=
  row_decoded_column integerGrams directData pair2237 pair0396 396 pair_query0396.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2237 pair0396 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2237
    pair0396 58 62 6 15 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2237.permutations pair_query0396.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2237 pair0396 2237 396 76 2 7 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2237 pair_query0396 holo_map076
    holo_dim2 holo_nums2 entry_holo2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 6 15 62 148 3 10 6 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3892 ordered_query1067 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 15 6 62 216 3 9 6 18 (-1)
    (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3901 ordered_query0464 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0168
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 6 15 58 216 3 12 4 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4160 ordered_query1063
    mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0220 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 15 6 58 148 3 12 3 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4169 ordered_query0460 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0219 (by decide +kernel) )) scalar063_01)

theorem coefficient_2237_0455 :
    rowColumnCheck integerGrams directData pair2237 455 = true :=
  row_decoded_column integerGrams directData pair2237 pair0455 455 pair_query0455.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2237 pair0455 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2237 pair0455 58 62 7 14 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2237.permutations
    pair_query0455.permutations (row_hnum_of_cached_queries integerGrams directData pair2237 pair0455 2237 455 76 2 7 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2237
    pair_query0455 holo_map076 holo_dim2 holo_nums2 entry_holo2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 7 14 62 156 3 9 6 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3893 ordered_query1000 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58
    14 7 62 208 3 10 6 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3900 ordered_query0531 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 7 14 58 208 3 12 3 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query4161 ordered_query0996 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0219 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62
    14 7 58 156 3 12 4 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4168 ordered_query0527 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0220 (by decide +kernel) )) scalar063_02)

theorem coefficient_2237_1007 :
    rowColumnCheck integerGrams directData pair2237 1007 = true :=
  row_decoded_column integerGrams directData pair2237 pair1007 1007 pair_query1007.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2237 pair1007 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2237 pair1007 58 62 17 21 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2237.permutations
    pair_query1007.permutations (row_hnum_of_cached_queries integerGrams directData pair2237 pair1007 2237 1007 76 2 7 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2237
    pair_query1007 holo_map076 holo_dim2 holo_nums2 entry_holo2_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 17 21 62 18 2 11 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3903 ordered_query1469 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0314 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 21 17 62 94 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3907 ordered_query1201 mixed_map094 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 17 21 58 94 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query4171 ordered_query1465 mixed_map094 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62
    21 17 58 18 2 15 2 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4175 ordered_query1197 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0422 (by decide +kernel) )) scalar063_05)

theorem coefficient_2237_1336 :
    rowColumnCheck integerGrams directData pair2237 1336 = true :=
  row_decoded_column integerGrams directData pair2237 pair1336 1336 pair_query1336.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2237 pair1336 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2237 pair1336 58 62 24 28 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2237.permutations
    pair_query1336.permutations (row_hnum_of_cached_queries integerGrams directData pair2237 pair1336 2237 1336 76 2 7 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2237
    pair_query1336 holo_map076 holo_dim2 holo_nums2 entry_holo2_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 24 28 62 50 2 11 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3910 ordered_query1938 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0314 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 28 24 62 126 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3914 ordered_query1670 mixed_map126 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 24 28 58 126 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query4178 ordered_query1934 mixed_map126 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62
    28 24 58 50 2 15 2 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4182 ordered_query1666 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0422 (by decide +kernel) )) scalar063_05)

theorem coefficient_2237_1616 :
    rowColumnCheck integerGrams directData pair2237 1616 = true :=
  row_decoded_column integerGrams directData pair2237 pair1616 1616 pair_query1616.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2237 pair1616 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2237 pair1616 58 62 31 35 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2237.permutations
    pair_query1616.permutations (row_hnum_of_cached_queries integerGrams directData pair2237 pair1616 2237 1616 76 2 7 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2237
    pair_query1616 holo_map076 holo_dim2 holo_nums2 entry_holo2_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 31 35 62 48 2 11 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3917 ordered_query2407 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0314 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 35 31 62 124 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3921 ordered_query2139 First066Data.first066_mixed_map124
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 31 35 58 124 4 4 2 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4185 ordered_query2403 First066Data.first066_mixed_map124 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 62 35 31 58 48 2 15 2 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4189 ordered_query2135
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0422 (by decide +kernel) )) scalar063_05)

theorem coefficient_2237_1847 :
    rowColumnCheck integerGrams directData pair2237 1847 = true :=
  row_decoded_column integerGrams directData pair2237 pair1847 1847 pair_query1847.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2237 pair1847 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2237 pair1847 58 62 38 42 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2237.permutations
    pair_query1847.permutations (row_hnum_of_cached_queries integerGrams directData pair2237 pair1847 2237 1847 76 2 7 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2237
    pair_query1847 holo_map076 holo_dim2 holo_nums2 entry_holo2_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 38 42 62 17 1 31 25 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3924 ordered_query2876 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1265 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 42 38 62 93 3 16 14 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3928 ordered_query2608 mixed_map093
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 38 42 58 93 3 17 15 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query4192 ordered_query2872 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0321 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 62 42 38 58 17 1 35 21 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4196 ordered_query2604
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1421 (by decide +kernel) )) scalar063_00)

theorem coefficient_2237_2092 :
    rowColumnCheck integerGrams directData pair2237 2092 = true :=
  row_decoded_column integerGrams directData pair2237 pair2092 2092 pair_query2092.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2237 pair2092 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2237 pair2092 58 62 48 52 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2237.permutations
    pair_query2092.permutations (row_hnum_of_cached_queries integerGrams directData pair2237 pair2092 2237 2092 76 2 7 6 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2237
    pair_query2092 holo_map076 holo_dim2 holo_nums2 entry_holo2_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 48 52 62 1 1 31 25 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query3934 ordered_query3546 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1265 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 52 48 62 77 3 16 14 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3938 ordered_query3278 mixed_map077 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 48 52 58 77 3 17 15 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885)
    IntegerQuarticData.mixed3 ordered_query4202 ordered_query3542 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62
    52 48 58 1 1 35 21 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4206 ordered_query3274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1421 (by decide +kernel) )) scalar063_00)

theorem coefficient_2237_2237 :
    rowColumnCheck integerGrams directData pair2237 2237 = true :=
  row_decoded_column integerGrams directData pair2237 pair2237 2237 pair_query2237.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2237 pair2237 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2237
    pair2237 58 62 58 62 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query2237.permutations pair_query2237.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2237 pair2237 2237 2237 76 2 7 7 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query2237 pair_query2237 holo_map076
    holo_dim2 holo_nums2 entry_holo2_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 58 62 62 0 0 58 62 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query3944 ordered_query4216 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3948 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 62
    58 62 76 2 7 7 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3948 ordered_query3948 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0203 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 58 62 58 76 2 16 16 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query4212
    ordered_query4212 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0464 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 62 58 58 0 0 62 58 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query4216 ordered_query3944 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4212 (by decide +kernel) )) scalar063_06)

theorem coefficient_2238_0013 :
    rowColumnCheck integerGrams directData pair2238 13 = true :=
  row_decoded_column integerGrams directData pair2238 pair0013 13 pair_query0013.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2238 pair0013 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2238 pair0013 58 63 0 13 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query2238.permutations
    pair_query0013.permutations (row_hnum_of_cached_queries integerGrams directData pair2238 pair0013 2238 13 72 2 7 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query2238
    pair_query0013 holo_map072 holo_dim2 holo_nums2 entry_holo2_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 0 13 63 24 2 17 4 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3886 ordered_query0934 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0480 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 13 0 63 80 2 11 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3899 ordered_query0063 First066Data.first066_mixed_map080
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0308 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 0 13 58 80 2 17 2 28 1 1 (-3077298693035345688689974194)
    (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query4221 ordered_query0929 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0478 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 63 13 0 58 24 2 13 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query4234 ordered_query0058
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0364 (by decide +kernel) )) scalar063_04)

theorem coefficient_2238_0078 :
    rowColumnCheck integerGrams directData pair2238 78 = true :=
  row_decoded_column integerGrams directData pair2238 pair0078 78 pair_query0078.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2238 pair0078 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2238 pair0078 58 63 1 12 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query2238.permutations
    pair_query0078.permutations (row_hnum_of_cached_queries integerGrams directData pair2238 pair0078 2238 78 72 2 7 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query2238
    pair_query0078 holo_map072 holo_dim2 holo_nums2 entry_holo2_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 1 12 63 16 1 11 6 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query3887 ordered_query0867 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0446 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 12 1 63 88 3 8 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3898 ordered_query0130 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 1 12 58 88 3 11 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query4222 ordered_query0862 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63
    12 1 58 16 1 16 1 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query4233 ordered_query0125 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0641 (by decide +kernel) )) scalar063_03)

theorem coefficient_2238_0146 :
    rowColumnCheck integerGrams directData pair2238 146 = true :=
  row_decoded_column integerGrams directData pair2238 pair0146 146 pair_query0146.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2238 pair0146 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2238 pair0146 58 63 2 15 0 0 0 0 0 pair_query2238.permutations pair_query0146.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2238 pair0146 2238 146 72 2 7 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2238 pair_query0146 holo_map072 holo_dim2 holo_nums2 entry_holo2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 2
    15 63 144 2 19 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3888 ordered_query1068 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0536 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 15 2 63 216 3 9 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3901 ordered_query0197 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 2 15 58 216 3 11 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4223 ordered_query1063 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 15 2 58 144 2 13 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4236 ordered_query0192
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0372 (by decide +kernel) )) scalar065_10)

theorem coefficient_2238_0209 :
    rowColumnCheck integerGrams directData pair2238 209 = true :=
  row_decoded_column integerGrams directData pair2238 pair0209 209 pair_query0209.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2238 pair0209 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2238 pair0209 58 63 3 14 0 0 0 0 0 pair_query2238.permutations pair_query0209.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2238 pair0209 2238 209 72 2 7 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2238 pair_query0209 holo_map072 holo_dim2 holo_nums2 entry_holo2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 3
    14 63 152 2 18 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3889 ordered_query1001 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0508 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 14 3 63 208 3 10 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3900 ordered_query0264 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 3 14 58 208 3 11 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4224 ordered_query0996 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 14 3 58 152 2 13 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4235 ordered_query0259
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0373 (by decide +kernel) )) scalar065_10)

theorem coefficient_2238_0267 :
    rowColumnCheck integerGrams directData pair2238 267 = true :=
  row_decoded_column integerGrams directData pair2238 pair0267 267 pair_query0267.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2238 pair0267 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2238 pair0267 58 63 4 9 0 0 0 0 0 pair_query2238.permutations pair_query0267.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2238 pair0267 2238 267 72 2 7 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2238 pair_query0267 holo_map072 holo_dim2 holo_nums2 entry_holo2_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58
    4 9 63 28 3 8 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3890 ordered_query0666 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0149 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 9 4 63 84 2 11 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3895 ordered_query0331 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 4 9 58 84 2 19 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4225 ordered_query0661 First066Data.first066_mixed_map084
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0534 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 9 4 58 28 3 13 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4230
    ordered_query0326 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0235 (by decide +kernel) )) scalar065_10)

theorem coefficient_2238_0328 :
    rowColumnCheck integerGrams directData pair2238 328 = true :=
  row_decoded_column integerGrams directData pair2238 pair0328 328 pair_query0328.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2238 pair0328 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2238 pair0328 58 63 5 8 0 0 0 0 0 pair_query2238.permutations pair_query0328.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2238 pair0328 2238 328 72 2 7 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2238 pair_query0328 holo_map072 holo_dim2 holo_nums2 entry_holo2_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58
    5 8 63 20 2 11 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3891 ordered_query0599 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0316 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 8 5 63 92 3 8 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3894 ordered_query0398 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 5 8 58 92 3 13 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4226 ordered_query0594 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 8 5 58 20 2 19 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4229 ordered_query0393
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0534 (by decide +kernel) )) scalar065_10)

theorem coefficient_2238_0392 :
    rowColumnCheck integerGrams directData pair2238 392 = true :=
  row_decoded_column integerGrams directData pair2238 pair0392 392 pair_query0392.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2238 pair0392 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2238 pair0392 58 63 6 11 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2238.permutations
    pair_query0392.permutations (row_hnum_of_cached_queries integerGrams directData pair2238 pair0392 2238 392 72 2 7 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2238
    pair_query0392 holo_map072 holo_dim2 holo_nums2 entry_holo2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 6 11 63 148 3 10 5 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3892 ordered_query0800 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58
    11 6 63 220 3 9 5 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3897 ordered_query0465 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 6 11 58 220 3 13 4 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query4227 ordered_query0795 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0238 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63
    11 6 58 148 3 13 3 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4232 ordered_query0460 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0237 (by decide +kernel) )) scalar063_02)

theorem coefficient_2238_0451 :
    rowColumnCheck integerGrams directData pair2238 451 = true :=
  row_decoded_column integerGrams directData pair2238 pair0451 451 pair_query0451.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2238 pair0451 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2238
    pair0451 58 63 7 10 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2238.permutations pair_query0451.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2238 pair0451 2238 451 72 2 7 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2238 pair_query0451 holo_map072
    holo_dim2 holo_nums2 entry_holo2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 7 10 63 156 3 9 5 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3893 ordered_query0733 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 10 7 63 212 3 10 5 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3896 ordered_query0532 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0185
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 7 10 58 212 3 13 3 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4228 ordered_query0728
    mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 10 7 58 156 3 13 4 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4231 ordered_query0527 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0238 (by decide +kernel) )) scalar063_01)

theorem coefficient_2238_1008 :
    rowColumnCheck integerGrams directData pair2238 1008 = true :=
  row_decoded_column integerGrams directData pair2238 pair1008 1008 pair_query1008.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2238 pair1008 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2238 pair1008 58 63 17 22 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2238.permutations
    pair_query1008.permutations (row_hnum_of_cached_queries integerGrams directData pair2238 pair1008 2238 1008 72 2 7 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2238
    pair_query1008 holo_map072 holo_dim2 holo_nums2 entry_holo2_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 17 22 63 18 2 11 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3903 ordered_query1537 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0315 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 22 17 63 90 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3908 ordered_query1202 mixed_map090 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 17 22 58 90 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query4238 ordered_query1532 mixed_map090 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63
    22 17 58 18 2 16 2 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4243 ordered_query1197 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0450 (by decide +kernel) )) scalar063_05)

theorem coefficient_2238_1337 :
    rowColumnCheck integerGrams directData pair2238 1337 = true :=
  row_decoded_column integerGrams directData pair2238 pair1337 1337 pair_query1337.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2238 pair1337 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2238 pair1337 58 63 24 29 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2238.permutations
    pair_query1337.permutations (row_hnum_of_cached_queries integerGrams directData pair2238 pair1337 2238 1337 72 2 7 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2238
    pair_query1337 holo_map072 holo_dim2 holo_nums2 entry_holo2_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 24 29 63 50 2 11 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3910 ordered_query2006 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0315 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 29 24 63 122 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3915 ordered_query1671 mixed_map122 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 24 29 58 122 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query4245 ordered_query2001 mixed_map122 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63
    29 24 58 50 2 16 2 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4250 ordered_query1666 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0450 (by decide +kernel) )) scalar063_05)

theorem coefficient_2238_1617 :
    rowColumnCheck integerGrams directData pair2238 1617 = true :=
  row_decoded_column integerGrams directData pair2238 pair1617 1617 pair_query1617.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2238 pair1617 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2238 pair1617 58 63 31 36 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2238.permutations
    pair_query1617.permutations (row_hnum_of_cached_queries integerGrams directData pair2238 pair1617 2238 1617 72 2 7 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2238
    pair_query1617 holo_map072 holo_dim2 holo_nums2 entry_holo2_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 31 36 63 48 2 11 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3917 ordered_query2475 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0315 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 36 31 63 120 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3922 ordered_query2140 First066Data.first066_mixed_map120
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 31 36 58 120 4 4 2 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4252 ordered_query2470 First066Data.first066_mixed_map120 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 63 36 31 58 48 2 16 2 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4257 ordered_query2135
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0450 (by decide +kernel) )) scalar063_05)

theorem coefficient_2238_1848 :
    rowColumnCheck integerGrams directData pair2238 1848 = true :=
  row_decoded_column integerGrams directData pair2238 pair1848 1848 pair_query1848.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2238 pair1848 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2238 pair1848 58 63 38 43 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2238.permutations
    pair_query1848.permutations (row_hnum_of_cached_queries integerGrams directData pair2238 pair1848 2238 1848 72 2 7 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2238
    pair_query1848 holo_map072 holo_dim2 holo_nums2 entry_holo2_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 38 43 63 17 1 31 26 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3924 ordered_query2944 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 43 38 63 89 3 16 14 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3929 ordered_query2609 mixed_map089
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 38 43 58 89 3 17 15 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query4259 ordered_query2939 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0321 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 63 43 38 58 17 1 36 21 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4264 ordered_query2604
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1461 (by decide +kernel) )) scalar063_00)

theorem coefficient_2238_2093 :
    rowColumnCheck integerGrams directData pair2238 2093 = true :=
  row_decoded_column integerGrams directData pair2238 pair2093 2093 pair_query2093.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2238 pair2093 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2238 pair2093 58 63 48 53 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2238.permutations
    pair_query2093.permutations (row_hnum_of_cached_queries integerGrams directData pair2238 pair2093 2238 2093 72 2 7 6 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2238
    pair_query2093 holo_map072 holo_dim2 holo_nums2 entry_holo2_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 48 53 63 1 1 31 26 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query3934 ordered_query3614 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1266 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 53 48 63 73 3 16 14 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3939 ordered_query3279 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 48 53 58 73 3 17 15 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885)
    IntegerQuarticData.mixed3 ordered_query4269 ordered_query3609 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63
    53 48 58 1 1 36 21 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4274 ordered_query3274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1461 (by decide +kernel) )) scalar063_00)

theorem coefficient_2238_2238 :
    rowColumnCheck integerGrams directData pair2238 2238 = true :=
  row_decoded_column integerGrams directData pair2238 pair2238 2238 pair_query2238.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2238 pair2238 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2238
    pair2238 58 63 58 63 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query2238.permutations pair_query2238.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2238 pair2238 2238 2238 72 2 7 7 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query2238 pair_query2238 holo_map072
    holo_dim2 holo_nums2 entry_holo2_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 58 63 63 0 0 58 63 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query3944 ordered_query4284 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3949 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 63
    58 63 72 2 7 7 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3949 ordered_query3949 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0203 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 58 63 58 72 2 16 16 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query4279
    ordered_query4279 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0464 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 63 58 58 0 0 63 58 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query4284 ordered_query3944 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4279 (by decide +kernel) )) scalar063_06)

theorem coefficient_2239_0017 :
    rowColumnCheck integerGrams directData pair2239 17 = true :=
  row_decoded_column integerGrams directData pair2239 pair0017 17 pair_query0017.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2239 pair0017 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2239 pair0017 58 64 0 17 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query2239.permutations
    pair_query0017.permutations (row_hnum_of_cached_queries integerGrams directData pair2239 pair0017 2239 17 10 2 7 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query2239
    pair_query0017 holo_map010 holo_dim2 holo_nums2 entry_holo2_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 0 17 64 24 2 17 5 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3886 ordered_query1203 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0481 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 17 0 64 18 2 11 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3903 ordered_query0064 First066Data.first066_mixed_map018
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0308 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 0 17 58 18 2 17 2 28 1 1 (-3077298693035345688689974194)
    (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query4288 ordered_query1197 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0478 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 17 0 58 24 2 14 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query4305 ordered_query0058
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0392 (by decide +kernel) )) scalar063_04)

theorem coefficient_2239_0082 :
    rowColumnCheck integerGrams directData pair2239 82 = true :=
  row_decoded_column integerGrams directData pair2239 pair0082 82 pair_query0082.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2239 pair0082 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2239 pair0082 58 64 1 16 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query2239.permutations
    pair_query0082.permutations (row_hnum_of_cached_queries integerGrams directData pair2239 pair0082 2239 82 10 2 7 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query2239
    pair_query0082 holo_map010 holo_dim2 holo_nums2 entry_holo2_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 1 16 64 16 1 11 7 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query3887 ordered_query1136 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0447 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 16 1 64 26 3 8 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3902 ordered_query0131 First066Data.first066_mixed_map026
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 1 16 58 26 3 11 1 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query4289 ordered_query1130 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0199 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 16 1 58 16 1 17 1 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query4304 ordered_query0125 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0681 (by decide +kernel) )) scalar063_03)

theorem coefficient_2239_0150 :
    rowColumnCheck integerGrams directData pair2239 150 = true :=
  row_decoded_column integerGrams directData pair2239 pair0150 150 pair_query0150.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2239 pair0150 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2239 pair0150 58 64 2 19 0 0 0 0 0 pair_query2239.permutations pair_query0150.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2239 pair0150 2239 150 10 2 7 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2239 pair_query0150 holo_map010 holo_dim2 holo_nums2 entry_holo2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 2
    19 64 144 2 19 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3888 ordered_query1337 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0537 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 19 2 64 154 3 9 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3905 ordered_query0198 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 2 19 58 154 3 11 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4290 ordered_query1331
    First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 19 2 58 144 2 14 8 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4307 ordered_query0192 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0400 (by decide +kernel) )) scalar065_10)

theorem coefficient_2239_0213 :
    rowColumnCheck integerGrams directData pair2239 213 = true :=
  row_decoded_column integerGrams directData pair2239 pair0213 213 pair_query0213.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2239 pair0213 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2239 pair0213 58 64 3 18 0 0 0 0 0 pair_query2239.permutations pair_query0213.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2239 pair0213 2239 213 10 2 7 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2239 pair_query0213 holo_map010 holo_dim2 holo_nums2 entry_holo2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 3
    18 64 152 2 18 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3889 ordered_query1270 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0509 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 18 3 64 146 3 10 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3904 ordered_query0265 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 3 18 58 146 3 11 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4291 ordered_query1264
    First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 18 3 58 152 2 14 9 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4306 ordered_query0259 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0401 (by decide +kernel) )) scalar065_10)

theorem coefficient_2239_0340 :
    rowColumnCheck integerGrams directData pair2239 340 = true :=
  row_decoded_column integerGrams directData pair2239 pair0340 340 pair_query0340.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2239 pair0340 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2239 pair0340 58 64 5 20 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2239.permutations
    pair_query0340.permutations (row_hnum_of_cached_queries integerGrams directData pair2239 pair0340 2239 340 10 2 7 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2239
    pair_query0340 holo_map010 holo_dim2 holo_nums2 entry_holo2_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 5 20 64 20 2 11 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3891 ordered_query1404 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0313 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 20 5 64 30 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3906 ordered_query0399 mixed_map030 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 5 20 58 30 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query4293 ordered_query1398 mixed_map030 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64
    20 5 58 20 2 14 2 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4308 ordered_query0393 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0394 (by decide +kernel) )) scalar063_05)

theorem coefficient_2239_0579 :
    rowColumnCheck integerGrams directData pair2239 579 = true :=
  row_decoded_column integerGrams directData pair2239 pair0579 579 pair_query0579.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2239 pair0579 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2239 pair0579 58 64 9 21 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2239.permutations
    pair_query0579.permutations (row_hnum_of_cached_queries integerGrams directData pair2239 pair0579 2239 579 10 2 7 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2239
    pair_query0579 holo_map010 holo_dim2 holo_nums2 entry_holo2_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 9 21 64 84 2 11 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3895 ordered_query1471 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0313 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 21 9 64 94 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3907 ordered_query0667 mixed_map094 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 9 21 58 94 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query4297 ordered_query1465 mixed_map094 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64
    21 9 58 84 2 14 2 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4309 ordered_query0661 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0394 (by decide +kernel) )) scalar063_05)

theorem coefficient_2239_0802 :
    rowColumnCheck integerGrams directData pair2239 802 = true :=
  row_decoded_column integerGrams directData pair2239 pair0802 802 pair_query0802.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2239 pair0802 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2239 pair0802 58 64 13 22 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2239.permutations
    pair_query0802.permutations (row_hnum_of_cached_queries integerGrams directData pair2239 pair0802 2239 802 10 2 7 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2239
    pair_query0802 holo_map010 holo_dim2 holo_nums2 entry_holo2_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 13 22 64 80 2 11 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3899 ordered_query1538 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0313 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 22 13 64 90 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3908 ordered_query0935 mixed_map090 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 13 22 58 90 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query4301 ordered_query1532 mixed_map090 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64
    22 13 58 80 2 14 2 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4310 ordered_query0929 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0394 (by decide +kernel) )) scalar063_05)

theorem coefficient_2239_1296 :
    rowColumnCheck integerGrams directData pair2239 1296 = true :=
  row_decoded_column integerGrams directData pair2239 pair1296 1296 pair_query1296.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2239 pair1296 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2239 pair1296 58 64 23 31 0 0 0 0 0 pair_query2239.permutations pair_query1296.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2239 pair1296 2239 1296 10 2 7 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2239 pair_query1296 holo_map010 holo_dim2 holo_nums2 entry_holo2_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58
    23 31 64 58 3 8 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3909 ordered_query2141 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0150 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 31 23 64 48 2 11 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3917 ordered_query1605 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 23 31 58 48 2 19 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4311 ordered_query2135
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0534 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 31 23 58 58 3 12 1 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4319 ordered_query1599 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_2239_1338 :
    rowColumnCheck integerGrams directData pair2239 1338 = true :=
  row_decoded_column integerGrams directData pair2239 pair1338 1338 pair_query1338.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2239 pair1338 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2239 pair1338 58 64 24 30 0 0 0 0 0 pair_query2239.permutations pair_query1338.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2239 pair1338 2239 1338 10 2 7 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2239 pair_query1338 holo_map010 holo_dim2 holo_nums2 entry_holo2_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58
    24 30 64 50 2 11 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3910 ordered_query2074 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0317 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 30 24 64 56 3 8 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3916 ordered_query1672 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 24 30 58 56 3 13 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4312 ordered_query2068
    First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 30 24 58 50 2 18 2 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query4318 ordered_query1666 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0506 (by decide +kernel) )) scalar065_10)

theorem coefficient_2239_1383 :
    rowColumnCheck integerGrams directData pair2239 1383 = true :=
  row_decoded_column integerGrams directData pair2239 pair1383 1383 pair_query1383.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2239 pair1383 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2239 pair1383 58 64 25 33 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2239.permutations
    pair_query1383.permutations (row_hnum_of_cached_queries integerGrams directData pair2239 pair1383 2239 1383 10 2 7 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2239
    pair_query1383 holo_map010 holo_dim2 holo_nums2 entry_holo2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 25 33 64 178 3 10 6 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3911 ordered_query2275 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0186 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 33 25 64 184 3 9 5 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3919 ordered_query1739
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 25 33 58 184 3 13 4 18 (-1) (-1)
    (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4313 ordered_query2269 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0238 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 33 25 58 178 3 12 3 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
    ordered_query4321 ordered_query1733 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0219 (by decide +kernel) )) scalar063_02)

theorem coefficient_2239_1423 :
    rowColumnCheck integerGrams directData pair2239 1423 = true :=
  row_decoded_column integerGrams directData pair2239 pair1423 1423 pair_query1423.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2239 pair1423 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2239
    pair1423 58 64 26 32 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2239.permutations pair_query1423.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2239 pair1423 2239 1423 10 2 7 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2239 pair_query1423 holo_map010
    holo_dim2 holo_nums2 entry_holo2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 26 32 64 186 3 9 6 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3912 ordered_query2208 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 32
    26 64 176 3 10 5 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3918 ordered_query1806 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 26 32 58 176 3 13 3 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920
    IntegerQuarticData.mixed3 ordered_query4314 ordered_query2202 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0237 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 64 32 26 58 186 3 12 4 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4320 ordered_query1800 First066Data.first066_mixed_map186
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0220 (by decide +kernel) )) scalar063_01)

theorem coefficient_2239_1849 :
    rowColumnCheck integerGrams directData pair2239 1849 = true :=
  row_decoded_column integerGrams directData pair2239 pair1849 1849 pair_query1849.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2239 pair1849 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2239 pair1849 58 64 38 44 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2239.permutations
    pair_query1849.permutations (row_hnum_of_cached_queries integerGrams directData pair2239 pair1849 2239 1849 10 2 7 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2239
    pair_query1849 holo_map010 holo_dim2 holo_nums2 entry_holo2_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 38 44 64 17 1 31 27 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3924 ordered_query3012 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 44 38 64 27 3 16 14 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3930 ordered_query2610 mixed_map027
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 38 44 58 27 3 17 15 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query4326 ordered_query3006 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0321 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 44 38 58 17 1 37 21 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4332 ordered_query2604
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1501 (by decide +kernel) )) scalar063_00)

theorem coefficient_2239_2094 :
    rowColumnCheck integerGrams directData pair2239 2094 = true :=
  row_decoded_column integerGrams directData pair2239 pair2094 2094 pair_query2094.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2239 pair2094 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2239 pair2094 58 64 48 54 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2239.permutations
    pair_query2094.permutations (row_hnum_of_cached_queries integerGrams directData pair2239 pair2094 2239 2094 10 2 7 6 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2239
    pair_query2094 holo_map010 holo_dim2 holo_nums2 entry_holo2_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 48 54 64 1 1 31 27 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query3934 ordered_query3682 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1267 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 54 48 64 11 3 16 14 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3940 ordered_query3280 mixed_map011 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 48 54 58 11 3 17 15 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885)
    IntegerQuarticData.mixed3 ordered_query4336 ordered_query3676 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64
    54 48 58 1 1 37 21 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4342 ordered_query3274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1501 (by decide +kernel) )) scalar063_00)

theorem coefficient_2239_2239 :
    rowColumnCheck integerGrams directData pair2239 2239 = true :=
  row_decoded_column integerGrams directData pair2239 pair2239 2239 pair_query2239.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2239 pair2239 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2239
    pair2239 58 64 58 64 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query2239.permutations pair_query2239.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2239 pair2239 2239 2239 10 2 7 7 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query2239 pair_query2239 holo_map010
    holo_dim2 holo_nums2 entry_holo2_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 58 64 64 0 0 58 64 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query3944 ordered_query4352 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3950 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 64
    58 64 10 2 7 7 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3950 ordered_query3950 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0203 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 58 64 58 10 2 16 16 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query4346
    ordered_query4346 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0464 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 64 58 58 0 0 64 58 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query4352 ordered_query3944 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4346 (by decide +kernel) )) scalar063_06)

theorem coefficient_2240_0024 :
    rowColumnCheck integerGrams directData pair2240 24 = true :=
  row_decoded_column integerGrams directData pair2240 pair0024 24 pair_query0024.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2240 pair0024 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2240 pair0024 58 65 0 24 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query2240.permutations
    pair_query0024.permutations (row_hnum_of_cached_queries integerGrams directData pair2240 pair0024 2240 24 42 2 7 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query2240
    pair_query0024 holo_map042 holo_dim2 holo_nums2 entry_holo2_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 0 24 65 24 2 17 6 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3886 ordered_query1673 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0482 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 24 0 65 50 2 11 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3910 ordered_query0065 First066Data.first066_mixed_map050
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0308 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 0 24 58 50 2 17 2 28 1 1 (-3077298693035345688689974194)
    (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query4355 ordered_query1666 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0478 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 65 24 0 58 24 2 15 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query4379 ordered_query0058
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0420 (by decide +kernel) )) scalar063_04)

theorem coefficient_2240_0089 :
    rowColumnCheck integerGrams directData pair2240 89 = true :=
  row_decoded_column integerGrams directData pair2240 pair0089 89 pair_query0089.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2240 pair0089 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2240 pair0089 58 65 1 23 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query2240.permutations
    pair_query0089.permutations (row_hnum_of_cached_queries integerGrams directData pair2240 pair0089 2240 89 42 2 7 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query2240
    pair_query0089 holo_map042 holo_dim2 holo_nums2 entry_holo2_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 1 23 65 16 1 11 8 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query3887 ordered_query1606 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0448 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 23 1 65 58 3 8 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3909 ordered_query0132 First066Data.first066_mixed_map058
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 1 23 58 58 3 11 1 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query4356 ordered_query1599 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0199 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 65 23 1 58 16 1 18 1 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query4378 ordered_query0125 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0721 (by decide +kernel) )) scalar063_03)

theorem coefficient_2240_0157 :
    rowColumnCheck integerGrams directData pair2240 157 = true :=
  row_decoded_column integerGrams directData pair2240 pair0157 157 pair_query0157.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2240 pair0157 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2240 pair0157 58 65 2 26 0 0 0 0 0 pair_query2240.permutations pair_query0157.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2240 pair0157 2240 157 42 2 7 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2240 pair_query0157 holo_map042 holo_dim2 holo_nums2 entry_holo2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 2
    26 65 144 2 19 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3888 ordered_query1807 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0538 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 26 2 65 186 3 9 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3912 ordered_query0199 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 2 26 58 186 3 11 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4357 ordered_query1800
    First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 26 2 58 144 2 15 8 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4381 ordered_query0192 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0428 (by decide +kernel) )) scalar065_10)

theorem coefficient_2240_0220 :
    rowColumnCheck integerGrams directData pair2240 220 = true :=
  row_decoded_column integerGrams directData pair2240 pair0220 220 pair_query0220.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2240 pair0220 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2240 pair0220 58 65 3 25 0 0 0 0 0 pair_query2240.permutations pair_query0220.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2240 pair0220 2240 220 42 2 7 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2240 pair_query0220 holo_map042 holo_dim2 holo_nums2 entry_holo2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 3
    25 65 152 2 18 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3889 ordered_query1740 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0510 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 25 3 65 178 3 10 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3911 ordered_query0266 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 3 25 58 178 3 11 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4358 ordered_query1733
    First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 25 3 58 152 2 15 9 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4380 ordered_query0259 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0429 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
