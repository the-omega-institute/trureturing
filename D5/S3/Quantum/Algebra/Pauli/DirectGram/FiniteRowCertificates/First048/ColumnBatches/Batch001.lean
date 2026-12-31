/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First048/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First048/ColumnBatches/Batch001.coefficient_2090_0740
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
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

theorem coefficient_2090_0740 :
    rowColumnCheck integerGrams directData pair2090 740 = true :=
  row_decoded_column integerGrams directData pair2090 pair0740 740 pair_query0740.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2090 pair0740 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2090 pair0740 48 50 12 14 0 0 0 0 0 pair_query2090.permutations pair_query0740.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2090 pair0740 2090 740 136 1 18 3 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2090 pair_query0740 holo_map136 holo_dim1 holo_nums1 entry_holo1_0363 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    48 12 14 50 89 3 8 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3228 ordered_query0988 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0147 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 14 12 50 209 3 10 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3230 ordered_query0854 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 12 14 48 209 3 8 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3362 ordered_query0986 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 14 12 48 89 3 10 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3364 ordered_query0852 mixed_map089
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0181 (by decide +kernel) )) scalar065_10)

theorem coefficient_2090_0795 :
    rowColumnCheck integerGrams directData pair2090 795 = true :=
  row_decoded_column integerGrams directData pair2090 pair0795 795 pair_query0795.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2090 pair0795 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2090 pair0795 48 50 13 15 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2090.permutations
    pair_query0795.permutations (row_hnum_of_cached_queries integerGrams directData pair2090 pair0795 2090 795 136 1 18 13 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query2090 pair_query0795 holo_map136 holo_dim1 holo_nums1 entry_holo1_0373 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 13 15 50 81 2 11 4 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3229 ordered_query1055 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0312 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 15 13 50 217 3 9 3 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3231 ordered_query0921 mixed_map217
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 13 15 48 217 3 10 4 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3363 ordered_query1053 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0184 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 15 13 48 81 2 13 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3365 ordered_query0919 mixed_map081
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0366 (by decide +kernel) )) scalar065_12)

theorem coefficient_2090_0954 :
    rowColumnCheck integerGrams directData pair2090 954 = true :=
  row_decoded_column integerGrams directData pair2090 pair0954 954 pair_query0954.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2090 pair0954 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2090 pair0954 48 50 16 18 0 0 0 0 0 pair_query2090.permutations pair_query0954.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2090 pair0954 2090 954 136 1 18 4 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2090 pair_query0954 holo_map136 holo_dim1 holo_nums1 entry_holo1_0364 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    48 16 18 50 27 3 8 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3232 ordered_query1256 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0147 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 18 16 50 147 3 10 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3234 ordered_query1122 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 16 18 48 147 3 8 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3366 ordered_query1254 mixed_map147 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 18 16 48 27 3 10 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3368 ordered_query1120 mixed_map027
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0181 (by decide +kernel) )) scalar065_10)

theorem coefficient_2090_1005 :
    rowColumnCheck integerGrams directData pair2090 1005 = true :=
  row_decoded_column integerGrams directData pair2090 pair1005 1005 pair_query1005.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2090 pair1005 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2090 pair1005 48 50 17 19 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2090.permutations
    pair_query1005.permutations (row_hnum_of_cached_queries integerGrams directData pair2090 pair1005 2090 1005 136 1 18 14 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query2090 pair_query1005 holo_map136 holo_dim1 holo_nums1 entry_holo1_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 17 19 50 19 2 11 4 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3233 ordered_query1323 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0312 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 19 17 50 155 3 9 3 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3235 ordered_query1189 mixed_map155
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 17 19 48 155 3 10 4 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3367 ordered_query1321 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0184 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 19 17 48 19 2 13 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3369 ordered_query1187
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0366 (by decide +kernel) )) scalar065_12)

theorem coefficient_2090_1290 :
    rowColumnCheck integerGrams directData pair2090 1290 = true :=
  row_decoded_column integerGrams directData pair2090 pair1290 1290 pair_query1290.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2090 pair1290 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2090 pair1290 48 50 23 25 0 0 0 0 0 pair_query2090.permutations pair_query1290.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2090 pair1290 2090 1290 136 1 18 5 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2090 pair_query1290 holo_map136 holo_dim1 holo_nums1 entry_holo1_0365 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    48 23 25 50 59 3 8 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3239 ordered_query1725 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0147 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 25 23 50 179 3 10 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3241 ordered_query1591 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 23 25 48 179 3 8 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3373 ordered_query1723 mixed_map179 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 25 23 48 59 3 10 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3375 ordered_query1589 mixed_map059
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0181 (by decide +kernel) )) scalar065_10)

theorem coefficient_2090_1334 :
    rowColumnCheck integerGrams directData pair2090 1334 = true :=
  row_decoded_column integerGrams directData pair2090 pair1334 1334 pair_query1334.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2090 pair1334 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2090 pair1334 48 50 24 26 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2090.permutations
    pair_query1334.permutations (row_hnum_of_cached_queries integerGrams directData pair2090 pair1334 2090 1334 136 1 18 15 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query2090 pair_query1334 holo_map136 holo_dim1 holo_nums1 entry_holo1_0375 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 24 26 50 51 2 11 4 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3240 ordered_query1792 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0312 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 26 24 50 187 3 9 3 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3242 ordered_query1658 mixed_map187
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 24 26 48 187 3 10 4 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3374 ordered_query1790 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0184 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 26 24 48 51 2 13 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3376 ordered_query1656
    First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0366 (by decide +kernel) )) scalar065_12)

theorem coefficient_2090_1577 :
    rowColumnCheck integerGrams directData pair2090 1577 = true :=
  row_decoded_column integerGrams directData pair2090 pair1577 1577 pair_query1577.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2090 pair1577 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2090 pair1577 48 50 30 32 0 0 0 0 0 pair_query2090.permutations pair_query1577.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2090 pair1577 2090 1577 136 1 18 6 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2090 pair_query1577 holo_map136 holo_dim1 holo_nums1 entry_holo1_0366 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    48 30 32 50 57 3 8 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3246 ordered_query2194 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0147 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 32 30 50 177 3 10 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3248 ordered_query2060 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 30 32 48 177 3 8 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3380 ordered_query2192
    First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 32 30 48 57 3 10 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3382 ordered_query2058 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0181 (by decide +kernel) )) scalar065_10)

theorem coefficient_2090_1614 :
    rowColumnCheck integerGrams directData pair2090 1614 = true :=
  row_decoded_column integerGrams directData pair2090 pair1614 1614 pair_query1614.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2090 pair1614 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2090 pair1614 48 50 31 33 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2090.permutations
    pair_query1614.permutations (row_hnum_of_cached_queries integerGrams directData pair2090 pair1614 2090 1614 136 1 18 16 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query2090 pair_query1614 holo_map136 holo_dim1 holo_nums1 entry_holo1_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 31 33 50 49 2 11 4 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3247 ordered_query2261 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0312 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 33 31 50 185 3 9 3 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3249 ordered_query2127
    First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 31 33 48 185 3 10 4 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3381 ordered_query2259 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 33 31 48 49 2 13 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3383
    ordered_query2125 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0366 (by decide +kernel) )) scalar065_12)

theorem coefficient_2090_1815 :
    rowColumnCheck integerGrams directData pair2090 1815 = true :=
  row_decoded_column integerGrams directData pair2090 pair1815 1815 pair_query1815.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2090 pair1815 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2090 pair1815 48 50 37 39 0 0 0 0 0 pair_query2090.permutations pair_query1815.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2090 pair1815 2090 1815 136 1 18 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2090 pair_query1815 holo_map136 holo_dim1 holo_nums1 entry_holo1_0367 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    48 37 39 50 24 2 21 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3253 ordered_query2663 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0614
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 39 37 50 144 2 23 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3255 ordered_query2529 First066Data.first066_mixed_map144
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0668 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 37 39 48 144 2 21 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2
    ordered_query3387 ordered_query2661 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0614 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 39
    37 48 24 2 23 24 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3389 ordered_query2527 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0668 (by decide +kernel)
    )) scalar065_10)

theorem coefficient_2090_1845 :
    rowColumnCheck integerGrams directData pair2090 1845 = true :=
  row_decoded_column integerGrams directData pair2090 pair1845 1845 pair_query1845.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2090 pair1845 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2090 pair1845 48 50 38 40 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query2090.permutations
    pair_query1845.permutations (row_hnum_of_cached_queries integerGrams directData pair2090 pair1845 2090 1845 136 1 18 17 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query2090
    pair_query1845 holo_map136 holo_dim1 holo_nums1 entry_holo1_0377 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 38 40 50 16 1 21 33 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query3254 ordered_query2730 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0873 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 48 40 38 50 152 2 22 26 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query3256 ordered_query2596 First066Data.first066_mixed_map152
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0642 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 38 40 48 152 2 23 27 28 1 1 (-12620605340809135930962641940)
    (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query3388 ordered_query2728 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0671 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 40 38 48 16 1 23 31 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query3390 ordered_query2594
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0951 (by decide +kernel) )) scalar065_13)

theorem coefficient_2090_2070 :
    rowColumnCheck integerGrams directData pair2090 2070 = true :=
  row_decoded_column integerGrams directData pair2090 pair2070 2070 pair_query2070.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2090 pair2070 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2090 pair2070 48 50 47 49 0 0 0 0 0 pair_query2090.permutations pair_query2070.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2090 pair2070 2090 2070 136 1 18 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2090 pair_query2070 holo_map136 holo_dim1 holo_nums1 entry_holo1_0368 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    48 47 49 50 8 1 18 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3263 ordered_query3333 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0748 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 49 47 50 128 1 38 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3265 ordered_query3199 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 47 49 48 128 1 18 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3397 ordered_query3331 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0748 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 49 47 48 8 1 38 8 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3399
    ordered_query3197 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1528 (by decide +kernel) )) scalar065_10)

theorem coefficient_2090_2090 :
    rowColumnCheck integerGrams directData pair2090 2090 = true :=
  row_decoded_column integerGrams directData pair2090 pair2090 2090 pair_query2090.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2090 pair2090 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2090
    pair2090 48 50 48 50 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query2090.permutations pair_query2090.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2090 pair2090 2090 2090 136 1 18 18 20 (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query2090 pair_query2090 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0378 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 48 50 50 0 0 48 50 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query3264 ordered_query3400 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 50
    48 50 136 1 28 28 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query3266 ordered_query3266 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 48 50 48 136 1 38 38 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query3398
    ordered_query3398 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1558 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 50 48 48 0 0 50 48 67 1 1
    21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query3400 ordered_query3264 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3398 (by decide +kernel) )) scalar065_14)

theorem coefficient_2090_2225 :
    rowColumnCheck integerGrams directData pair2090 2225 = true :=
  row_decoded_column integerGrams directData pair2090 pair2225 2225 pair_query2225.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2090 pair2225 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2090 pair2225 48 50 57 59 0 0 0 0 0 pair_query2090.permutations pair_query2225.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2090 pair2225 2090 2225 136 1 18 9 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2090 pair_query2225 holo_map136 holo_dim1 holo_nums1 entry_holo1_0369 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    48 57 59 50 9 2 21 26 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3273 ordered_query4003 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0614 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 59 57 50 129 2 23 24 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3275 ordered_query3869 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0668 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 57 59 48 129 2 21 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3407 ordered_query4001 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0614 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 59 57 48 9 2 23 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3409
    ordered_query3867 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0668 (by decide +kernel) )) scalar065_10)

theorem coefficient_2090_2235 :
    rowColumnCheck integerGrams directData pair2090 2235 = true :=
  row_decoded_column integerGrams directData pair2090 pair2235 2235 pair_query2235.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2090 pair2235 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2090 pair2235 48 50 58 60 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query2090.permutations
    pair_query2235.permutations (row_hnum_of_cached_queries integerGrams directData pair2090 pair2235 2090 2235 136 1 18 19 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query2090
    pair_query2235 holo_map136 holo_dim1 holo_nums1 entry_holo1_0379 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 58 60 50 1 1 21 33 40 1 1 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query3274 ordered_query4070 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0873 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 48 60 58 50 137 2 22 26 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query3276 ordered_query3936 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0642 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 58 60 48 137 2 23 27 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query3408 ordered_query4068 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0671 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    60 58 48 1 1 23 31 40 1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query3410 ordered_query3934 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0951 (by decide +kernel) )) scalar065_13)

theorem coefficient_2091_0005 :
    rowColumnCheck integerGrams directData pair2091 5 = true :=
  row_decoded_column integerGrams directData pair2091 pair0005 5 pair_query0005.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2091 pair0005 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2091 pair0005 48 51 0 5 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query2091.permutations
    pair_query0005.permutations (row_hnum_of_cached_queries integerGrams directData pair2091 pair0005 2091 5 12 2 6 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query2091
    pair_query0005 holo_map012 holo_dim2 holo_nums2 entry_holo2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 0 5 51 25 2 17 2 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3216 ordered_query0386 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0478 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48
    5 0 51 21 2 11 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3221 ordered_query0051 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0308 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 0 5 48 21 2 17 2 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query3417
    ordered_query0383 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0478 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 5 0 48 25 2 11 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3422 ordered_query0048 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0308
    (by decide +kernel) )) scalar063_04)

theorem coefficient_2091_0070 :
    rowColumnCheck integerGrams directData pair2091 70 = true :=
  row_decoded_column integerGrams directData pair2091 pair0070 70 pair_query0070.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2091 pair0070 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2091 pair0070 48 51 1 4 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query2091.permutations
    pair_query0070.permutations (row_hnum_of_cached_queries integerGrams directData pair2091 pair0070 2091 70 12 2 6 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query2091
    pair_query0070 holo_map012 holo_dim2 holo_nums2 entry_holo2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 1 4 51 17 1 11 4 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query3217 ordered_query0319 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0444 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 48 4 1 51 29 3 8 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3220 ordered_query0118 mixed_map029 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 1 4 48 29 3 11 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3418 ordered_query0316 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    4 1 48 17 1 14 1 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3421 ordered_query0115 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0561 (by decide +kernel) )) scalar063_03)

theorem coefficient_2091_0138 :
    rowColumnCheck integerGrams directData pair2091 138 = true :=
  row_decoded_column integerGrams directData pair2091 pair0138 138 pair_query0138.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2091 pair0138 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2091 pair0138 48 51 2 7 0 0 0 0 0 pair_query2091.permutations pair_query0138.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2091 pair0138 2091 138 12 2 6 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2091 pair_query0138 holo_map012 holo_dim2 holo_nums2 entry_holo2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 2 7
    51 145 2 19 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3218 ordered_query0520 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0534 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 7 2 51 157 3 9 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3223 ordered_query0185 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 2 7 48 157 3 11 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3419 ordered_query0517 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 7 2 48 145 2 11 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3424 ordered_query0182 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0316 (by decide +kernel) )) scalar065_10)

theorem coefficient_2091_0201 :
    rowColumnCheck integerGrams directData pair2091 201 = true :=
  row_decoded_column integerGrams directData pair2091 pair0201 201 pair_query0201.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2091 pair0201 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2091 pair0201 48 51 3 6 0 0 0 0 0 pair_query2091.permutations pair_query0201.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2091 pair0201 2091 201 12 2 6 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2091 pair_query0201 holo_map012 holo_dim2 holo_nums2 entry_holo2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 3 6
    51 153 2 18 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3219 ordered_query0453 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0506 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 6 3 51 149 3 10 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3222 ordered_query0252 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 3 6 48 149 3 11 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3420 ordered_query0450 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 6 3 48 153 2 11 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3423 ordered_query0249 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0317 (by decide +kernel) )) scalar065_10)

theorem coefficient_2091_0513 :
    rowColumnCheck integerGrams directData pair2091 513 = true :=
  row_decoded_column integerGrams directData pair2091 pair0513 513 pair_query0513.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2091 pair0513 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2091 pair0513 48 51 8 13 0 0 0 0 0 pair_query2091.permutations pair_query0513.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2091 pair0513 2091 513 12 2 6 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2091 pair_query0513 holo_map012 holo_dim2 holo_nums2 entry_holo2_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 8
    13 51 93 3 8 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3224 ordered_query0922 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0150 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 13 8 51 81 2 11 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3229 ordered_query0587 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 8 13 48 81 2 19 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3425 ordered_query0919 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0534 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 13 8 48 93 3 12 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3430 ordered_query0584 mixed_map093
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_2091_0570 :
    rowColumnCheck integerGrams directData pair2091 570 = true :=
  row_decoded_column integerGrams directData pair2091 pair0570 570 pair_query0570.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2091 pair0570 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2091 pair0570 48 51 9 12 0 0 0 0 0 pair_query2091.permutations pair_query0570.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2091 pair0570 2091 570 12 2 6 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2091 pair_query0570 holo_map012 holo_dim2 holo_nums2 entry_holo2_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 9
    12 51 85 2 11 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3225 ordered_query0855 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0317 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 12 9 51 89 3 8 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3228 ordered_query0654 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 9 12 48 89 3 13 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3426 ordered_query0852 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 12 9 48 85 2 18 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3429 ordered_query0651 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0506 (by decide +kernel) )) scalar065_10)

theorem coefficient_2091_0630 :
    rowColumnCheck integerGrams directData pair2091 630 = true :=
  row_decoded_column integerGrams directData pair2091 pair0630 630 pair_query0630.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2091 pair0630 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2091 pair0630 48 51 10 15 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2091.permutations
    pair_query0630.permutations (row_hnum_of_cached_queries integerGrams directData pair2091 pair0630 2091 630 12 2 6 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2091
    pair_query0630 holo_map012 holo_dim2 holo_nums2 entry_holo2_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 10 15 51 213 3 10 6 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3226 ordered_query1056 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0186 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 15 10 51 217 3 9 5 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3231 ordered_query0721 mixed_map217
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 10 15 48 217 3 13 4 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3427 ordered_query1053 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 15 10 48 213 3 12 3 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3432 ordered_query0718 mixed_map213
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0219 (by decide +kernel) )) scalar063_02)

theorem coefficient_2091_0685 :
    rowColumnCheck integerGrams directData pair2091 685 = true :=
  row_decoded_column integerGrams directData pair2091 pair0685 685 pair_query0685.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2091 pair0685 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2091
    pair0685 48 51 11 14 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2091.permutations pair_query0685.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2091 pair0685 2091 685 12 2 6 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2091 pair_query0685 holo_map012 holo_dim2
    holo_nums2 entry_holo2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 11 14 51 221 3 9 6 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3227 ordered_query0989 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 14 11 51 209 3 10 5 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3230 ordered_query0788 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0185
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 11 14 48 209 3 13 3 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3428 ordered_query0986
    mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 14 11 48 221 3 12 4 18 (-1) (-1)
    11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3431 ordered_query0785 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0220
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2091_1006 :
    rowColumnCheck integerGrams directData pair2091 1006 = true :=
  row_decoded_column integerGrams directData pair2091 pair1006 1006 pair_query1006.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2091 pair1006 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2091 pair1006 48 51 17 20 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2091.permutations
    pair_query1006.permutations (row_hnum_of_cached_queries integerGrams directData pair2091 pair1006 2091 1006 12 2 6 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2091
    pair_query1006 holo_map012 holo_dim2 holo_nums2 entry_holo2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 17 20 51 19 2 11 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3233 ordered_query1391 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0313 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 48 20 17 51 31 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3236 ordered_query1190 mixed_map031 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 17 20 48 31 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3434 ordered_query1388 mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    20 17 48 19 2 14 2 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3437 ordered_query1187 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0394 (by decide +kernel) )) scalar063_05)

theorem coefficient_2091_1335 :
    rowColumnCheck integerGrams directData pair2091 1335 = true :=
  row_decoded_column integerGrams directData pair2091 pair1335 1335 pair_query1335.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2091 pair1335 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2091 pair1335 48 51 24 27 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2091.permutations
    pair_query1335.permutations (row_hnum_of_cached_queries integerGrams directData pair2091 pair1335 2091 1335 12 2 6 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2091
    pair_query1335 holo_map012 holo_dim2 holo_nums2 entry_holo2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 24 27 51 51 2 11 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3240 ordered_query1860 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0313 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 48 27 24 51 63 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3243 ordered_query1659 mixed_map063 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 24 27 48 63 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3441 ordered_query1857 mixed_map063 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    27 24 48 51 2 14 2 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3444 ordered_query1656 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0394 (by decide +kernel) )) scalar063_05)

theorem coefficient_2091_1615 :
    rowColumnCheck integerGrams directData pair2091 1615 = true :=
  row_decoded_column integerGrams directData pair2091 pair1615 1615 pair_query1615.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2091 pair1615 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2091 pair1615 48 51 31 34 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2091.permutations
    pair_query1615.permutations (row_hnum_of_cached_queries integerGrams directData pair2091 pair1615 2091 1615 12 2 6 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2091
    pair_query1615 holo_map012 holo_dim2 holo_nums2 entry_holo2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 31 34 51 49 2 11 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3247 ordered_query2329 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0313 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 48 34 31 51 61 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3250 ordered_query2128 mixed_map061 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 31 34 48 61 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3448 ordered_query2326 mixed_map061 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    34 31 48 49 2 14 2 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3451 ordered_query2125 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0394 (by decide +kernel) )) scalar063_05)

theorem coefficient_2091_1846 :
    rowColumnCheck integerGrams directData pair2091 1846 = true :=
  row_decoded_column integerGrams directData pair2091 pair1846 1846 pair_query1846.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2091 pair1846 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2091 pair1846 48 51 38 41 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2091.permutations
    pair_query1846.permutations (row_hnum_of_cached_queries integerGrams directData pair2091 pair1846 2091 1846 12 2 6 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2091
    pair_query1846 holo_map012 holo_dim2 holo_nums2 entry_holo2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 38 41 51 16 1 21 34 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3254 ordered_query2798 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0874 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 41 38 51 28 3 14 16 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3257 ordered_query2597 mixed_map028
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 38 41 48 28 3 15 17 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3455 ordered_query2795 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 41 38 48 16 1 24 31 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3458 ordered_query2594
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0991 (by decide +kernel) )) scalar063_00)

theorem coefficient_2091_2091 :
    rowColumnCheck integerGrams directData pair2091 2091 = true :=
  row_decoded_column integerGrams directData pair2091 pair2091 2091 pair_query2091.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2091 pair2091 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2091
    pair2091 48 51 48 51 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query2091.permutations pair_query2091.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2091 pair2091 2091 2091 12 2 6 6 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query2091 pair_query2091 holo_map012
    holo_dim2 holo_nums2 entry_holo2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 48 51 51 0 0 48 51 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query3264 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3267 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 51
    48 51 12 2 6 6 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3267 ordered_query3267 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 48 51 48 12 2 15 15 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3465
    ordered_query3465 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0435 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 51 48 48 0 0 51 48 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3468 ordered_query3264 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3465 (by decide +kernel) )) scalar063_06)

theorem coefficient_2091_2236 :
    rowColumnCheck integerGrams directData pair2091 2236 = true :=
  row_decoded_column integerGrams directData pair2091 pair2236 2236 pair_query2236.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2091 pair2236 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2091 pair2236 48 51 58 61 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2091.permutations
    pair_query2236.permutations (row_hnum_of_cached_queries integerGrams directData pair2091 pair2236 2091 2236 12 2 6 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2091
    pair_query2236 holo_map012 holo_dim2 holo_nums2 entry_holo2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 58 61 51 1 1 21 34 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query3274 ordered_query4138 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0874 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 48 61 58 51 13 3 14 16 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3277 ordered_query3937 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 58 61 48 13 3 15 17 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885)
    IntegerQuarticData.mixed3 ordered_query3475 ordered_query4135 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    61 58 48 1 1 24 31 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3478 ordered_query3934 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0991 (by decide +kernel) )) scalar063_00)

theorem coefficient_2092_0009 :
    rowColumnCheck integerGrams directData pair2092 9 = true :=
  row_decoded_column integerGrams directData pair2092 pair0009 9 pair_query0009.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2092 pair0009 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2092 pair0009 48 52 0 9 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query2092.permutations
    pair_query0009.permutations (row_hnum_of_cached_queries integerGrams directData pair2092 pair0009 2092 9 76 2 6 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query2092
    pair_query0009 holo_map076 holo_dim2 holo_nums2 entry_holo2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 0 9 52 25 2 17 3 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3216 ordered_query0655 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0479 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48
    9 0 52 85 2 11 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3225 ordered_query0052 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0308 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 0 9 48 85 2 17 2 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query3484
    ordered_query0651 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0478 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 9 0 48 25 2 12 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3493 ordered_query0048 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0336
    (by decide +kernel) )) scalar063_04)

theorem coefficient_2092_0074 :
    rowColumnCheck integerGrams directData pair2092 74 = true :=
  row_decoded_column integerGrams directData pair2092 pair0074 74 pair_query0074.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2092 pair0074 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2092 pair0074 48 52 1 8 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query2092.permutations
    pair_query0074.permutations (row_hnum_of_cached_queries integerGrams directData pair2092 pair0074 2092 74 76 2 6 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query2092
    pair_query0074 holo_map076 holo_dim2 holo_nums2 entry_holo2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 1 8 52 17 1 11 5 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query3217 ordered_query0588 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0445 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 48 8 1 52 93 3 8 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3224 ordered_query0119 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 1 8 48 93 3 11 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3485 ordered_query0584 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    8 1 48 17 1 15 1 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3492 ordered_query0115 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0601 (by decide +kernel) )) scalar063_03)

theorem coefficient_2092_0142 :
    rowColumnCheck integerGrams directData pair2092 142 = true :=
  row_decoded_column integerGrams directData pair2092 pair0142 142 pair_query0142.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2092 pair0142 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2092 pair0142 48 52 2 11 0 0 0 0 0 pair_query2092.permutations pair_query0142.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2092 pair0142 2092 142 76 2 6 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2092 pair_query0142 holo_map076 holo_dim2 holo_nums2 entry_holo2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 2
    11 52 145 2 19 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3218 ordered_query0789 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0535 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 11 2 52 221 3 9 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3227 ordered_query0186 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 2 11 48 221 3 11 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3486 ordered_query0785 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 11 2 48 145 2 12 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3495 ordered_query0182 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0344 (by decide +kernel) )) scalar065_10)

theorem coefficient_2092_0205 :
    rowColumnCheck integerGrams directData pair2092 205 = true :=
  row_decoded_column integerGrams directData pair2092 pair0205 205 pair_query0205.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2092 pair0205 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2092 pair0205 48 52 3 10 0 0 0 0 0 pair_query2092.permutations pair_query0205.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2092 pair0205 2092 205 76 2 6 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2092 pair_query0205 holo_map076 holo_dim2 holo_nums2 entry_holo2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 3
    10 52 153 2 18 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3219 ordered_query0722 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0507 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 10 3 52 213 3 10 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3226 ordered_query0253 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 3 10 48 213 3 11 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3487 ordered_query0718 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 10 3 48 153 2 12 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3494 ordered_query0249 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0345 (by decide +kernel) )) scalar065_10)

theorem coefficient_2092_0271 :
    rowColumnCheck integerGrams directData pair2092 271 = true :=
  row_decoded_column integerGrams directData pair2092 pair0271 271 pair_query0271.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2092 pair0271 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2092 pair0271 48 52 4 13 0 0 0 0 0 pair_query2092.permutations pair_query0271.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2092 pair0271 2092 271 76 2 6 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2092 pair_query0271 holo_map076 holo_dim2 holo_nums2 entry_holo2_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48
    4 13 52 29 3 8 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3220 ordered_query0923 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0150 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 13 4 52 81 2 11 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3229 ordered_query0320 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 4 13 48 81 2 18 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3488 ordered_query0919 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0506 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 13 4 48 29 3 12 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3497 ordered_query0316 mixed_map029
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_2092_0332 :
    rowColumnCheck integerGrams directData pair2092 332 = true :=
  row_decoded_column integerGrams directData pair2092 pair0332 332 pair_query0332.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2092 pair0332 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2092 pair0332 48 52 5 12 0 0 0 0 0 pair_query2092.permutations pair_query0332.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2092 pair0332 2092 332 76 2 6 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2092 pair_query0332 holo_map076 holo_dim2 holo_nums2 entry_holo2_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48
    5 12 52 21 2 11 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3221 ordered_query0856 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0317 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 12 5 52 89 3 8 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3228 ordered_query0387 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 5 12 48 89 3 12 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3489 ordered_query0852 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0217 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 12 5 48 21 2 18 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3496 ordered_query0383 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0506 (by decide +kernel) )) scalar065_10)

theorem coefficient_2092_0396 :
    rowColumnCheck integerGrams directData pair2092 396 = true :=
  row_decoded_column integerGrams directData pair2092 pair0396 396 pair_query0396.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2092 pair0396 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2092
    pair0396 48 52 6 15 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2092.permutations pair_query0396.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2092 pair0396 2092 396 76 2 6 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2092 pair_query0396 holo_map076
    holo_dim2 holo_nums2 entry_holo2_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 6 15 52 149 3 10 6 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3222 ordered_query1057 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 15 6 52 217 3 9 6 18 (-1)
    (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3231 ordered_query0454 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0168
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 6 15 48 217 3 12 4 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3490 ordered_query1053
    mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0220 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 15 6 48 149 3 12 3 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3499 ordered_query0450 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0219 (by decide +kernel) )) scalar063_01)

theorem coefficient_2092_0455 :
    rowColumnCheck integerGrams directData pair2092 455 = true :=
  row_decoded_column integerGrams directData pair2092 pair0455 455 pair_query0455.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2092 pair0455 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2092 pair0455 48 52 7 14 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2092.permutations
    pair_query0455.permutations (row_hnum_of_cached_queries integerGrams directData pair2092 pair0455 2092 455 76 2 6 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2092
    pair_query0455 holo_map076 holo_dim2 holo_nums2 entry_holo2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 7 14 52 157 3 9 6 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3223 ordered_query0990 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48
    14 7 52 209 3 10 6 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3230 ordered_query0521 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 7 14 48 209 3 12 3 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3491 ordered_query0986 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0219 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    14 7 48 157 3 12 4 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3498 ordered_query0517 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0220 (by decide +kernel) )) scalar063_02)

theorem coefficient_2092_1007 :
    rowColumnCheck integerGrams directData pair2092 1007 = true :=
  row_decoded_column integerGrams directData pair2092 pair1007 1007 pair_query1007.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2092 pair1007 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2092 pair1007 48 52 17 21 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2092.permutations
    pair_query1007.permutations (row_hnum_of_cached_queries integerGrams directData pair2092 pair1007 2092 1007 76 2 6 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2092
    pair_query1007 holo_map076 holo_dim2 holo_nums2 entry_holo2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 17 21 52 19 2 11 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3233 ordered_query1459 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0314 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 48 21 17 52 95 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3237 ordered_query1191 mixed_map095 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 17 21 48 95 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3501 ordered_query1455 mixed_map095 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    21 17 48 19 2 15 2 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3505 ordered_query1187 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0422 (by decide +kernel) )) scalar063_05)

theorem coefficient_2092_1336 :
    rowColumnCheck integerGrams directData pair2092 1336 = true :=
  row_decoded_column integerGrams directData pair2092 pair1336 1336 pair_query1336.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2092 pair1336 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2092 pair1336 48 52 24 28 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2092.permutations
    pair_query1336.permutations (row_hnum_of_cached_queries integerGrams directData pair2092 pair1336 2092 1336 76 2 6 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2092
    pair_query1336 holo_map076 holo_dim2 holo_nums2 entry_holo2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 24 28 52 51 2 11 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3240 ordered_query1928 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0314 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 48 28 24 52 127 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3244 ordered_query1660 mixed_map127 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 24 28 48 127 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3508 ordered_query1924 mixed_map127 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    28 24 48 51 2 15 2 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3512 ordered_query1656 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0422 (by decide +kernel) )) scalar063_05)

theorem coefficient_2092_1616 :
    rowColumnCheck integerGrams directData pair2092 1616 = true :=
  row_decoded_column integerGrams directData pair2092 pair1616 1616 pair_query1616.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2092 pair1616 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2092 pair1616 48 52 31 35 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2092.permutations
    pair_query1616.permutations (row_hnum_of_cached_queries integerGrams directData pair2092 pair1616 2092 1616 76 2 6 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2092
    pair_query1616 holo_map076 holo_dim2 holo_nums2 entry_holo2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 31 35 52 49 2 11 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3247 ordered_query2397 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0314 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 48 35 31 52 125 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3251 ordered_query2129 mixed_map125 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 31 35 48 125 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3515 ordered_query2393 mixed_map125 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    35 31 48 49 2 15 2 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3519 ordered_query2125 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0422 (by decide +kernel) )) scalar063_05)

theorem coefficient_2092_1847 :
    rowColumnCheck integerGrams directData pair2092 1847 = true :=
  row_decoded_column integerGrams directData pair2092 pair1847 1847 pair_query1847.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2092 pair1847 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2092 pair1847 48 52 38 42 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2092.permutations
    pair_query1847.permutations (row_hnum_of_cached_queries integerGrams directData pair2092 pair1847 2092 1847 76 2 6 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2092
    pair_query1847 holo_map076 holo_dim2 holo_nums2 entry_holo2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 38 42 52 16 1 21 35 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3254 ordered_query2866 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0875 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 42 38 52 92 3 14 16 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3258 ordered_query2598 mixed_map092
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 38 42 48 92 3 15 17 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3522 ordered_query2862 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 42 38 48 16 1 25 31 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3526 ordered_query2594
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1031 (by decide +kernel) )) scalar063_00)

theorem coefficient_2092_2092 :
    rowColumnCheck integerGrams directData pair2092 2092 = true :=
  row_decoded_column integerGrams directData pair2092 pair2092 2092 pair_query2092.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2092 pair2092 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2092
    pair2092 48 52 48 52 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query2092.permutations pair_query2092.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2092 pair2092 2092 2092 76 2 6 6 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query2092 pair_query2092 holo_map076
    holo_dim2 holo_nums2 entry_holo2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 48 52 52 0 0 48 52 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query3264 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 52
    48 52 76 2 6 6 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3268 ordered_query3268 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 48 52 48 76 2 15 15 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3532
    ordered_query3532 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0435 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 52 48 48 0 0 52 48 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3536 ordered_query3264 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3532 (by decide +kernel) )) scalar063_06)

theorem coefficient_2092_2237 :
    rowColumnCheck integerGrams directData pair2092 2237 = true :=
  row_decoded_column integerGrams directData pair2092 pair2237 2237 pair_query2237.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2092 pair2237 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2092 pair2237 48 52 58 62 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2092.permutations
    pair_query2237.permutations (row_hnum_of_cached_queries integerGrams directData pair2092 pair2237 2092 2237 76 2 6 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2092
    pair_query2237 holo_map076 holo_dim2 holo_nums2 entry_holo2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 58 62 52 1 1 21 35 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query3274 ordered_query4206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0875 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 48 62 58 52 77 3 14 16 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3278 ordered_query3938 mixed_map077 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 58 62 48 77 3 15 17 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885)
    IntegerQuarticData.mixed3 ordered_query3542 ordered_query4202 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    62 58 48 1 1 25 31 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3546 ordered_query3934 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1031 (by decide +kernel) )) scalar063_00)

theorem coefficient_2093_0013 :
    rowColumnCheck integerGrams directData pair2093 13 = true :=
  row_decoded_column integerGrams directData pair2093 pair0013 13 pair_query0013.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2093 pair0013 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2093 pair0013 48 53 0 13 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query2093.permutations
    pair_query0013.permutations (row_hnum_of_cached_queries integerGrams directData pair2093 pair0013 2093 13 72 2 6 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query2093
    pair_query0013 holo_map072 holo_dim2 holo_nums2 entry_holo2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 0 13 53 25 2 17 4 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3216 ordered_query0924 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0480 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48
    13 0 53 81 2 11 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3229 ordered_query0053 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0308 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 0 13 48 81 2 17 2 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query3551
    ordered_query0919 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0478 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 13 0 48 25 2 13 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3564 ordered_query0048 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0364
    (by decide +kernel) )) scalar063_04)

theorem coefficient_2093_0078 :
    rowColumnCheck integerGrams directData pair2093 78 = true :=
  row_decoded_column integerGrams directData pair2093 pair0078 78 pair_query0078.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2093 pair0078 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2093 pair0078 48 53 1 12 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query2093.permutations
    pair_query0078.permutations (row_hnum_of_cached_queries integerGrams directData pair2093 pair0078 2093 78 72 2 6 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query2093
    pair_query0078 holo_map072 holo_dim2 holo_nums2 entry_holo2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 1 12 53 17 1 11 6 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query3217 ordered_query0857 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0446 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 48 12 1 53 89 3 8 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3228 ordered_query0120 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 1 12 48 89 3 11 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3552 ordered_query0852 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    12 1 48 17 1 16 1 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3563 ordered_query0115 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0641 (by decide +kernel) )) scalar063_03)

theorem coefficient_2093_0146 :
    rowColumnCheck integerGrams directData pair2093 146 = true :=
  row_decoded_column integerGrams directData pair2093 pair0146 146 pair_query0146.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2093 pair0146 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2093 pair0146 48 53 2 15 0 0 0 0 0 pair_query2093.permutations pair_query0146.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2093 pair0146 2093 146 72 2 6 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2093 pair_query0146 holo_map072 holo_dim2 holo_nums2 entry_holo2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 2
    15 53 145 2 19 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3218 ordered_query1058 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0536 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 15 2 53 217 3 9 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3231 ordered_query0187 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 2 15 48 217 3 11 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3553 ordered_query1053 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 15 2 48 145 2 13 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3566 ordered_query0182 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0372 (by decide +kernel) )) scalar065_10)

theorem coefficient_2093_0209 :
    rowColumnCheck integerGrams directData pair2093 209 = true :=
  row_decoded_column integerGrams directData pair2093 pair0209 209 pair_query0209.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2093 pair0209 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2093 pair0209 48 53 3 14 0 0 0 0 0 pair_query2093.permutations pair_query0209.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2093 pair0209 2093 209 72 2 6 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2093 pair_query0209 holo_map072 holo_dim2 holo_nums2 entry_holo2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 3
    14 53 153 2 18 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3219 ordered_query0991 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0508 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 14 3 53 209 3 10 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3230 ordered_query0254 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 3 14 48 209 3 11 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3554 ordered_query0986 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 14 3 48 153 2 13 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3565 ordered_query0249 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0373 (by decide +kernel) )) scalar065_10)

theorem coefficient_2093_0267 :
    rowColumnCheck integerGrams directData pair2093 267 = true :=
  row_decoded_column integerGrams directData pair2093 pair0267 267 pair_query0267.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2093 pair0267 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2093 pair0267 48 53 4 9 0 0 0 0 0 pair_query2093.permutations pair_query0267.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2093 pair0267 2093 267 72 2 6 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2093 pair_query0267 holo_map072 holo_dim2 holo_nums2 entry_holo2_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48
    4 9 53 29 3 8 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3220 ordered_query0656 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0149 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 48 9 4 53 85 2 11 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3225 ordered_query0321 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0316
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 4 9 48 85 2 19 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3555 ordered_query0651 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0534 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 9 4 48 29 3 13 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3560 ordered_query0316 mixed_map029
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0235 (by decide +kernel) )) scalar065_10)

theorem coefficient_2093_0328 :
    rowColumnCheck integerGrams directData pair2093 328 = true :=
  row_decoded_column integerGrams directData pair2093 pair0328 328 pair_query0328.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2093 pair0328 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2093 pair0328 48 53 5 8 0 0 0 0 0 pair_query2093.permutations pair_query0328.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2093 pair0328 2093 328 72 2 6 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2093 pair_query0328 holo_map072 holo_dim2 holo_nums2 entry_holo2_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48
    5 8 53 21 2 11 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3221 ordered_query0589 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0316 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 8 5 53 93 3 8 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3224 ordered_query0388 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 5 8 48 93 3 13 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3556 ordered_query0584 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 8 5 48 21 2 19 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3559 ordered_query0383 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0534 (by decide +kernel) )) scalar065_10)

theorem coefficient_2093_0392 :
    rowColumnCheck integerGrams directData pair2093 392 = true :=
  row_decoded_column integerGrams directData pair2093 pair0392 392 pair_query0392.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2093 pair0392 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2093 pair0392 48 53 6 11 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2093.permutations
    pair_query0392.permutations (row_hnum_of_cached_queries integerGrams directData pair2093 pair0392 2093 392 72 2 6 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2093
    pair_query0392 holo_map072 holo_dim2 holo_nums2 entry_holo2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 6 11 53 149 3 10 5 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3222 ordered_query0790 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48
    11 6 53 221 3 9 5 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3227 ordered_query0455 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 6 11 48 221 3 13 4 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3557 ordered_query0785 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0238 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    11 6 48 149 3 13 3 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3562 ordered_query0450 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0237 (by decide +kernel) )) scalar063_02)

theorem coefficient_2093_0451 :
    rowColumnCheck integerGrams directData pair2093 451 = true :=
  row_decoded_column integerGrams directData pair2093 pair0451 451 pair_query0451.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2093 pair0451 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2093
    pair0451 48 53 7 10 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2093.permutations pair_query0451.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2093 pair0451 2093 451 72 2 6 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2093 pair_query0451 holo_map072
    holo_dim2 holo_nums2 entry_holo2_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 7 10 53 157 3 9 5 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3223 ordered_query0723 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 10 7 53 213 3 10 5 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3226 ordered_query0522 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0185
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 7 10 48 213 3 13 3 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3558 ordered_query0718
    mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 10 7 48 157 3 13 4 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3561 ordered_query0517 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0238 (by decide +kernel) )) scalar063_01)

theorem coefficient_2093_1008 :
    rowColumnCheck integerGrams directData pair2093 1008 = true :=
  row_decoded_column integerGrams directData pair2093 pair1008 1008 pair_query1008.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2093 pair1008 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2093 pair1008 48 53 17 22 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2093.permutations
    pair_query1008.permutations (row_hnum_of_cached_queries integerGrams directData pair2093 pair1008 2093 1008 72 2 6 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2093
    pair_query1008 holo_map072 holo_dim2 holo_nums2 entry_holo2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 17 22 53 19 2 11 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3233 ordered_query1527 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0315 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 48 22 17 53 91 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3238 ordered_query1192 mixed_map091 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 17 22 48 91 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3568 ordered_query1522 mixed_map091 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    22 17 48 19 2 16 2 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3573 ordered_query1187 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0450 (by decide +kernel) )) scalar063_05)

theorem coefficient_2093_1337 :
    rowColumnCheck integerGrams directData pair2093 1337 = true :=
  row_decoded_column integerGrams directData pair2093 pair1337 1337 pair_query1337.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2093 pair1337 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2093 pair1337 48 53 24 29 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2093.permutations
    pair_query1337.permutations (row_hnum_of_cached_queries integerGrams directData pair2093 pair1337 2093 1337 72 2 6 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2093
    pair_query1337 holo_map072 holo_dim2 holo_nums2 entry_holo2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 24 29 53 51 2 11 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3240 ordered_query1996 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0315 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 48 29 24 53 123 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3245 ordered_query1661 mixed_map123 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 24 29 48 123 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3575 ordered_query1991 mixed_map123 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    29 24 48 51 2 16 2 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3580 ordered_query1656 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0450 (by decide +kernel) )) scalar063_05)

theorem coefficient_2093_1617 :
    rowColumnCheck integerGrams directData pair2093 1617 = true :=
  row_decoded_column integerGrams directData pair2093 pair1617 1617 pair_query1617.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2093 pair1617 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2093 pair1617 48 53 31 36 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2093.permutations
    pair_query1617.permutations (row_hnum_of_cached_queries integerGrams directData pair2093 pair1617 2093 1617 72 2 6 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2093
    pair_query1617 holo_map072 holo_dim2 holo_nums2 entry_holo2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 31 36 53 49 2 11 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3247 ordered_query2465 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0315 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 48 36 31 53 121 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3252 ordered_query2130 mixed_map121 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 31 36 48 121 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3582 ordered_query2460 mixed_map121 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    36 31 48 49 2 16 2 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3587 ordered_query2125 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0450 (by decide +kernel) )) scalar063_05)

theorem coefficient_2093_1848 :
    rowColumnCheck integerGrams directData pair2093 1848 = true :=
  row_decoded_column integerGrams directData pair2093 pair1848 1848 pair_query1848.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2093 pair1848 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2093 pair1848 48 53 38 43 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2093.permutations
    pair_query1848.permutations (row_hnum_of_cached_queries integerGrams directData pair2093 pair1848 2093 1848 72 2 6 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2093
    pair_query1848 holo_map072 holo_dim2 holo_nums2 entry_holo2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 38 43 53 16 1 21 36 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3254 ordered_query2934 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0876 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 43 38 53 88 3 14 16 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3259 ordered_query2599 mixed_map088
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 38 43 48 88 3 15 17 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3589 ordered_query2929 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 43 38 48 16 1 26 31 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3594 ordered_query2594
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1071 (by decide +kernel) )) scalar063_00)

theorem coefficient_2093_2093 :
    rowColumnCheck integerGrams directData pair2093 2093 = true :=
  row_decoded_column integerGrams directData pair2093 pair2093 2093 pair_query2093.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2093 pair2093 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2093
    pair2093 48 53 48 53 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query2093.permutations pair_query2093.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2093 pair2093 2093 2093 72 2 6 6 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query2093 pair_query2093 holo_map072
    holo_dim2 holo_nums2 entry_holo2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 48 53 53 0 0 48 53 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query3264 ordered_query3604 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3269 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 53
    48 53 72 2 6 6 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3269 ordered_query3269 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 48 53 48 72 2 15 15 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3599
    ordered_query3599 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0435 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 53 48 48 0 0 53 48 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3604 ordered_query3264 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3599 (by decide +kernel) )) scalar063_06)

theorem coefficient_2093_2238 :
    rowColumnCheck integerGrams directData pair2093 2238 = true :=
  row_decoded_column integerGrams directData pair2093 pair2238 2238 pair_query2238.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2093 pair2238 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2093 pair2238 48 53 58 63 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2093.permutations
    pair_query2238.permutations (row_hnum_of_cached_queries integerGrams directData pair2093 pair2238 2093 2238 72 2 6 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2093
    pair_query2238 holo_map072 holo_dim2 holo_nums2 entry_holo2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 58 63 53 1 1 21 36 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query3274 ordered_query4274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0876 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 48 63 58 53 73 3 14 16 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3279 ordered_query3939 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 58 63 48 73 3 15 17 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885)
    IntegerQuarticData.mixed3 ordered_query3609 ordered_query4269 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    63 58 48 1 1 26 31 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3614 ordered_query3934 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1071 (by decide +kernel) )) scalar063_00)

theorem coefficient_2094_0017 :
    rowColumnCheck integerGrams directData pair2094 17 = true :=
  row_decoded_column integerGrams directData pair2094 pair0017 17 pair_query0017.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2094 pair0017 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2094 pair0017 48 54 0 17 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query2094.permutations
    pair_query0017.permutations (row_hnum_of_cached_queries integerGrams directData pair2094 pair0017 2094 17 10 2 6 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query2094
    pair_query0017 holo_map010 holo_dim2 holo_nums2 entry_holo2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 0 17 54 25 2 17 5 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3216 ordered_query1193 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0481 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48
    17 0 54 19 2 11 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3233 ordered_query0054 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0308 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 0 17 48 19 2 17 2 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3618 ordered_query1187 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0478 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 54 17 0 48 25 2 14 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3635 ordered_query0048 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0392 (by decide +kernel) )) scalar063_04)

theorem coefficient_2094_0082 :
    rowColumnCheck integerGrams directData pair2094 82 = true :=
  row_decoded_column integerGrams directData pair2094 pair0082 82 pair_query0082.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2094 pair0082 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2094 pair0082 48 54 1 16 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query2094.permutations
    pair_query0082.permutations (row_hnum_of_cached_queries integerGrams directData pair2094 pair0082 2094 82 10 2 6 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query2094
    pair_query0082 holo_map010 holo_dim2 holo_nums2 entry_holo2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 1 16 54 17 1 11 7 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query3217 ordered_query1126 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0447 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 48 16 1 54 27 3 8 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3232 ordered_query0121 mixed_map027 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 1 16 48 27 3 11 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3619 ordered_query1120 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54
    16 1 48 17 1 17 1 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3634 ordered_query0115 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0681 (by decide +kernel) )) scalar063_03)

theorem coefficient_2094_0150 :
    rowColumnCheck integerGrams directData pair2094 150 = true :=
  row_decoded_column integerGrams directData pair2094 pair0150 150 pair_query0150.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2094 pair0150 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2094 pair0150 48 54 2 19 0 0 0 0 0 pair_query2094.permutations pair_query0150.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2094 pair0150 2094 150 10 2 6 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2094 pair_query0150 holo_map010 holo_dim2 holo_nums2 entry_holo2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 2
    19 54 145 2 19 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3218 ordered_query1327 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0537 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 19 2 54 155 3 9 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3235 ordered_query0188 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 2 19 48 155 3 11 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3620 ordered_query1321 mixed_map155 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 19 2 48 145 2 14 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3637 ordered_query0182 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0400 (by decide +kernel) )) scalar065_10)

theorem coefficient_2094_0213 :
    rowColumnCheck integerGrams directData pair2094 213 = true :=
  row_decoded_column integerGrams directData pair2094 pair0213 213 pair_query0213.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2094 pair0213 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2094 pair0213 48 54 3 18 0 0 0 0 0 pair_query2094.permutations pair_query0213.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2094 pair0213 2094 213 10 2 6 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2094 pair_query0213 holo_map010 holo_dim2 holo_nums2 entry_holo2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 3
    18 54 153 2 18 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3219 ordered_query1260 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0509 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 18 3 54 147 3 10 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3234 ordered_query0255 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 3 18 48 147 3 11 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3621 ordered_query1254 mixed_map147 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 18 3 48 153 2 14 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3636 ordered_query0249 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0401 (by decide +kernel) )) scalar065_10)

theorem coefficient_2094_0340 :
    rowColumnCheck integerGrams directData pair2094 340 = true :=
  row_decoded_column integerGrams directData pair2094 pair0340 340 pair_query0340.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2094 pair0340 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2094 pair0340 48 54 5 20 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2094.permutations
    pair_query0340.permutations (row_hnum_of_cached_queries integerGrams directData pair2094 pair0340 2094 340 10 2 6 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2094
    pair_query0340 holo_map010 holo_dim2 holo_nums2 entry_holo2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 5 20 54 21 2 11 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3221 ordered_query1394 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48
    20 5 54 31 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3236 ordered_query0389 mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 5 20 48 31 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3623
    ordered_query1388 mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 20 5 48 21 2 14 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3638 ordered_query0383 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0394
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2094_0579 :
    rowColumnCheck integerGrams directData pair2094 579 = true :=
  row_decoded_column integerGrams directData pair2094 pair0579 579 pair_query0579.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2094 pair0579 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2094 pair0579 48 54 9 21 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2094.permutations
    pair_query0579.permutations (row_hnum_of_cached_queries integerGrams directData pair2094 pair0579 2094 579 10 2 6 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2094
    pair_query0579 holo_map010 holo_dim2 holo_nums2 entry_holo2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 9 21 54 85 2 11 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3225 ordered_query1461 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48
    21 9 54 95 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3237 ordered_query0657 mixed_map095 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 9 21 48 95 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3627
    ordered_query1455 mixed_map095 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 21 9 48 85 2 14 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3639 ordered_query0651 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0394
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2094_0802 :
    rowColumnCheck integerGrams directData pair2094 802 = true :=
  row_decoded_column integerGrams directData pair2094 pair0802 802 pair_query0802.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2094 pair0802 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2094 pair0802 48 54 13 22 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2094.permutations
    pair_query0802.permutations (row_hnum_of_cached_queries integerGrams directData pair2094 pair0802 2094 802 10 2 6 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2094
    pair_query0802 holo_map010 holo_dim2 holo_nums2 entry_holo2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 13 22 54 81 2 11 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3229 ordered_query1528 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48
    22 13 54 91 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3238 ordered_query0925 mixed_map091 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 13 22 48 91 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3631
    ordered_query1522 mixed_map091 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 22 13 48 81 2 14 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3640 ordered_query0919 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0394
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2094_1296 :
    rowColumnCheck integerGrams directData pair2094 1296 = true :=
  row_decoded_column integerGrams directData pair2094 pair1296 1296 pair_query1296.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2094 pair1296 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2094 pair1296 48 54 23 31 0 0 0 0 0 pair_query2094.permutations pair_query1296.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2094 pair1296 2094 1296 10 2 6 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2094 pair_query1296 holo_map010 holo_dim2 holo_nums2 entry_holo2_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48
    23 31 54 59 3 8 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3239 ordered_query2131 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0150 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 31 23 54 49 2 11 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3247 ordered_query1595 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 23 31 48 49 2 19 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3641 ordered_query2125
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0534 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 31 23 48 59 3 12 1 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3649 ordered_query1589 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_2094_1338 :
    rowColumnCheck integerGrams directData pair2094 1338 = true :=
  row_decoded_column integerGrams directData pair2094 pair1338 1338 pair_query1338.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2094 pair1338 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2094 pair1338 48 54 24 30 0 0 0 0 0 pair_query2094.permutations pair_query1338.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2094 pair1338 2094 1338 10 2 6 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2094 pair_query1338 holo_map010 holo_dim2 holo_nums2 entry_holo2_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48
    24 30 54 51 2 11 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3240 ordered_query2064 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0317 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 30 24 54 57 3 8 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3246 ordered_query1662 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 24 30 48 57 3 13 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3642 ordered_query2058
    First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 30 24 48 51 2 18 2 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3648 ordered_query1656 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0506 (by decide +kernel) )) scalar065_10)

theorem coefficient_2094_1383 :
    rowColumnCheck integerGrams directData pair2094 1383 = true :=
  row_decoded_column integerGrams directData pair2094 pair1383 1383 pair_query1383.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2094 pair1383 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2094 pair1383 48 54 25 33 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2094.permutations
    pair_query1383.permutations (row_hnum_of_cached_queries integerGrams directData pair2094 pair1383 2094 1383 10 2 6 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2094
    pair_query1383 holo_map010 holo_dim2 holo_nums2 entry_holo2_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 25 33 54 179 3 10 6 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3241 ordered_query2265 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0186 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 33 25 54 185 3 9 5 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3249 ordered_query1729
    First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 25 33 48 185 3 13 4 18 (-1) (-1)
    (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3643 ordered_query2259 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0238 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 33 25 48 179 3 12 3 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
    ordered_query3651 ordered_query1723 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0219 (by decide +kernel) )) scalar063_02)

theorem coefficient_2094_1423 :
    rowColumnCheck integerGrams directData pair2094 1423 = true :=
  row_decoded_column integerGrams directData pair2094 pair1423 1423 pair_query1423.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2094 pair1423 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2094
    pair1423 48 54 26 32 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2094.permutations pair_query1423.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2094 pair1423 2094 1423 10 2 6 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2094 pair_query1423 holo_map010
    holo_dim2 holo_nums2 entry_holo2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 26 32 54 187 3 9 6 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3242 ordered_query2198 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 32 26 54 177 3 10 5 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3248 ordered_query1796 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 26 32 48 177 3 13 3 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3644
    ordered_query2192 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 32 26 48 187 3 12 4
    18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3650 ordered_query1790 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0220
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2094_1849 :
    rowColumnCheck integerGrams directData pair2094 1849 = true :=
  row_decoded_column integerGrams directData pair2094 pair1849 1849 pair_query1849.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2094 pair1849 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2094 pair1849 48 54 38 44 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2094.permutations
    pair_query1849.permutations (row_hnum_of_cached_queries integerGrams directData pair2094 pair1849 2094 1849 10 2 6 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2094
    pair_query1849 holo_map010 holo_dim2 holo_nums2 entry_holo2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 38 44 54 16 1 21 37 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3254 ordered_query3002 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0877 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 44 38 54 26 3 14 16 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3260 ordered_query2600
    First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 38 44 48 26 3 15 17 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3656 ordered_query2996 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 44 38 48 16 1 27 31 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query3662 ordered_query2594 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1111 (by decide +kernel) )) scalar063_00)

theorem coefficient_2094_2094 :
    rowColumnCheck integerGrams directData pair2094 2094 = true :=
  row_decoded_column integerGrams directData pair2094 pair2094 2094 pair_query2094.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2094 pair2094 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2094
    pair2094 48 54 48 54 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query2094.permutations pair_query2094.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2094 pair2094 2094 2094 10 2 6 6 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query2094 pair_query2094 holo_map010
    holo_dim2 holo_nums2 entry_holo2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 48 54 54 0 0 48 54 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query3264 ordered_query3672 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 54
    48 54 10 2 6 6 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3270 ordered_query3270 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 48 54 48 10 2 15 15 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3666
    ordered_query3666 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0435 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 54 48 48 0 0 54 48 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3672 ordered_query3264 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3666 (by decide +kernel) )) scalar063_06)

theorem coefficient_2094_2239 :
    rowColumnCheck integerGrams directData pair2094 2239 = true :=
  row_decoded_column integerGrams directData pair2094 pair2239 2239 pair_query2239.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2094 pair2239 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2094 pair2239 48 54 58 64 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2094.permutations
    pair_query2239.permutations (row_hnum_of_cached_queries integerGrams directData pair2094 pair2239 2094 2239 10 2 6 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2094
    pair_query2239 holo_map010 holo_dim2 holo_nums2 entry_holo2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 58 64 54 1 1 21 37 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query3274 ordered_query4342 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0877 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 48 64 58 54 11 3 14 16 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3280 ordered_query3940 mixed_map011 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 58 64 48 11 3 15 17 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885)
    IntegerQuarticData.mixed3 ordered_query3676 ordered_query4336 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54
    64 58 48 1 1 27 31 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3682 ordered_query3934 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1111 (by decide +kernel) )) scalar063_00)

theorem coefficient_2095_0024 :
    rowColumnCheck integerGrams directData pair2095 24 = true :=
  row_decoded_column integerGrams directData pair2095 pair0024 24 pair_query0024.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2095 pair0024 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2095 pair0024 48 55 0 24 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query2095.permutations
    pair_query0024.permutations (row_hnum_of_cached_queries integerGrams directData pair2095 pair0024 2095 24 42 2 6 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query2095
    pair_query0024 holo_map042 holo_dim2 holo_nums2 entry_holo2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 0 24 55 25 2 17 6 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3216 ordered_query1663 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0482 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48
    24 0 55 51 2 11 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3240 ordered_query0055 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0308 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 0 24 48 51 2 17 2 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3685 ordered_query1656 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0478 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 55 24 0 48 25 2 15 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3709 ordered_query0048 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0420 (by decide +kernel) )) scalar063_04)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
