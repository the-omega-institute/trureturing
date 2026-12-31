/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First027/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First027/ColumnBatches/Batch001.coefficient_1460_0206
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1460_0206 :
    rowColumnCheck integerGrams directData pair1460 206 = true :=
  row_decoded_column integerGrams directData pair1460 pair0206 206 pair_query0206.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair0206 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1460 pair0206 27 29 3 11 0 0 0 0 0 pair_query1460.permutations pair_query0206.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1460 pair0206 1460 206 68 1 15 3 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1460 pair_query0206 holo_map068 holo_dim1 holo_nums1 entry_holo1_0303 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    3 11 29 166 3 11 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1812 ordered_query0766 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0203 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 11 3 29 226 3 13 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1820 ordered_query0230 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0234 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 3 11 27 226 3 11 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1946 ordered_query0764 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0203 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 11 3 27 166 3 13 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1954 ordered_query0228 mixed_map166
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0234 (by decide +kernel) )) scalar065_10)

theorem coefficient_1460_0270 :
    rowColumnCheck integerGrams directData pair1460 270 = true :=
  row_decoded_column integerGrams directData pair1460 pair0270 270 pair_query0270.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair0270 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1460 pair0270 27 29 4 12 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query1460.permutations
    pair_query0270.permutations (row_hnum_of_cached_queries integerGrams directData pair1460 pair0270 1460 270 68 1 15 10 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query1460 pair_query0270 holo_map068 holo_dim1 holo_nums1 entry_holo1_0310 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 4 12 29 34 1 14 6 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query1813 ordered_query0833 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0566 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 12 4 29 102 2 18 8 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query1821 ordered_query0297 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0512 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 4 12 27 102 2 19 9 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query1947 ordered_query0831 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0541 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 12 4 27 34 1 16 4 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query1955 ordered_query0295
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0644 (by decide +kernel) )) scalar065_11)

theorem coefficient_1460_0333 :
    rowColumnCheck integerGrams directData pair1460 333 = true :=
  row_decoded_column integerGrams directData pair1460 pair0333 333 pair_query0333.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair0333 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1460 pair0333 27 29 5 13 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1460.permutations
    pair_query0333.permutations (row_hnum_of_cached_queries integerGrams directData pair1460 pair0333 1460 333 68 1 15 11 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1460 pair_query0333 holo_map068 holo_dim1 holo_nums1 entry_holo1_0311 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 5 13 29 42 2 11 4 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1814 ordered_query0900 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0312 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 13 5 29 110 3 12 5 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1822 ordered_query0364 mixed_map110
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0221 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 5 13 27 110 3 13 6 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1948 ordered_query0898 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 13 5 27 42 2 13 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1956 ordered_query0362 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0366 (by decide +kernel) )) scalar065_12)

theorem coefficient_1460_0395 :
    rowColumnCheck integerGrams directData pair1460 395 = true :=
  row_decoded_column integerGrams directData pair1460 pair0395 395 pair_query0395.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair0395 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1460 pair0395 27 29 6 14 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1460.permutations
    pair_query0395.permutations (row_hnum_of_cached_queries integerGrams directData pair1460 pair0395 1460 395 68 1 15 12 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1460 pair_query0395 holo_map068 holo_dim1 holo_nums1 entry_holo1_0312 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 6 14 29 170 2 11 4 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1815 ordered_query0967 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0312 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 14 6 29 238 3 12 5 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1823 ordered_query0431 mixed_map238
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0221 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 6 14 27 238 3 13 6 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1949 ordered_query0965 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 14 6 27 170 2 13 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1957 ordered_query0429 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0366 (by decide +kernel) )) scalar065_12)

theorem coefficient_1460_0456 :
    rowColumnCheck integerGrams directData pair1460 456 = true :=
  row_decoded_column integerGrams directData pair1460 pair0456 456 pair_query0456.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair0456 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1460 pair0456 27 29 7 15 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1460.permutations
    pair_query0456.permutations (row_hnum_of_cached_queries integerGrams directData pair1460 pair0456 1460 456 68 1 15 13 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1460 pair_query0456 holo_map068 holo_dim1 holo_nums1 entry_holo1_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 7 15 29 162 2 11 4 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1816 ordered_query1034 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0312 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 15 7 29 230 3 12 5 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1824 ordered_query0498 mixed_map230
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0221 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 7 15 27 230 3 13 6 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1950 ordered_query1032 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 15 7 27 162 2 13 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1958 ordered_query0496 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0366 (by decide +kernel) )) scalar065_12)

theorem coefficient_1460_0957 :
    rowColumnCheck integerGrams directData pair1460 957 = true :=
  row_decoded_column integerGrams directData pair1460 pair0957 957 pair_query0957.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair0957 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1460 pair0957 27 29 16 21 0 0 0 0 0 pair_query1460.permutations pair_query0957.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1460 pair0957 1460 957 68 1 15 4 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1460 pair_query0957 holo_map068 holo_dim1 holo_nums1 entry_holo1_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    16 21 29 36 2 21 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1825 ordered_query1436 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0614
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 21 16 29 96 2 23 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1830 ordered_query1101 First066Data.first066_mixed_map096
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0668 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 16 21 27 96 2 21 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2
    ordered_query1959 ordered_query1434 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0614 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 21
    16 27 36 2 23 24 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1964 ordered_query1099 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0668 (by decide +kernel)
    )) scalar065_10)

theorem coefficient_1460_1152 :
    rowColumnCheck integerGrams directData pair1460 1152 = true :=
  row_decoded_column integerGrams directData pair1460 pair1152 1152 pair_query1152.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair1152 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1460 pair1152 27 29 20 22 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1460.permutations
    pair_query1152.permutations (row_hnum_of_cached_queries integerGrams directData pair1460 pair1152 1460 1152 68 1 15 14 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1460
    pair_query1152 holo_map068 holo_dim1 holo_nums1 entry_holo1_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 20 22 29 32 1 24 36 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1829 ordered_query1503 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0996 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 27 22 20 29 100 2 22 26 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1831 ordered_query1369 First066Data.first066_mixed_map100
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0642 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 20 22 27 100 2 23 27 28 1 1 (-12620605340809135930962641940)
    (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1963 ordered_query1501 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0671 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 22 20 27 32 1 26 34 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query1965 ordered_query1367
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1074 (by decide +kernel) )) scalar065_13)

theorem coefficient_1460_1293 :
    rowColumnCheck integerGrams directData pair1460 1293 = true :=
  row_decoded_column integerGrams directData pair1460 pair1293 1293 pair_query1293.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair1293 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1460 pair1293 27 29 23 28 0 0 0 0 0 pair_query1460.permutations pair_query1293.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1460 pair1293 1460 1293 68 1 15 5 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1460 pair_query1293 holo_map068 holo_dim1 holo_nums1 entry_holo1_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    27 23 28 29 4 1 15 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1832 ordered_query1905 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0625 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 28 23 29 64 1 35 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1837 ordered_query1570 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1405 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 23 28 27 64 1 15 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1966 ordered_query1903 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0625 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 28 23 27 4 1 35 5 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1971 ordered_query1568 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1405 (by decide +kernel) )) scalar065_10)

theorem coefficient_1460_1460 :
    rowColumnCheck integerGrams directData pair1460 1460 = true :=
  row_decoded_column integerGrams directData pair1460 pair1460 1460 pair_query1460.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair1460 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1460
    pair1460 27 29 27 29 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query1460.permutations pair_query1460.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1460 pair1460 1460 1460 68 1 15 15 20 (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query1460 pair_query1460 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 27 29 29 0 0 27 29 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query1836 ordered_query1972 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1838 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 29
    27 29 68 1 25 25 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query1838 ordered_query1838 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 27 29 27 68 1 35 35 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query1970
    ordered_query1970 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1435 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 29 27 27 0 0 29 27 67 1 1
    21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query1972 ordered_query1836 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1970 (by decide +kernel) )) scalar065_14)

theorem coefficient_1460_1580 :
    rowColumnCheck integerGrams directData pair1460 1580 = true :=
  row_decoded_column integerGrams directData pair1460 pair1580 1580 pair_query1580.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair1580 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1460 pair1580 27 29 30 35 0 0 0 0 0 pair_query1460.permutations pair_query1580.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1460 pair1580 1460 1580 68 1 15 6 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1460 pair_query1580 holo_map068 holo_dim1 holo_nums1 entry_holo1_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    27 30 35 29 6 2 21 26 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1839 ordered_query2374 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0614 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 35 30 29 66 2 23 24 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1844 ordered_query2039 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0668 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 30 35 27 66 2 21 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1973 ordered_query2372 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0614 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 35 30 27 6 2 23 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1978 ordered_query2037 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0668 (by decide +kernel) )) scalar065_10)

theorem coefficient_1460_1719 :
    rowColumnCheck integerGrams directData pair1460 1719 = true :=
  row_decoded_column integerGrams directData pair1460 pair1719 1719 pair_query1719.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair1719 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1460 pair1719 27 29 34 36 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1460.permutations
    pair_query1719.permutations (row_hnum_of_cached_queries integerGrams directData pair1460 pair1719 1460 1719 68 1 15 16 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1460
    pair_query1719 holo_map068 holo_dim1 holo_nums1 entry_holo1_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 34 36 29 2 1 24 36 40 1 1 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1843 ordered_query2441 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0996 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 27 36 34 29 70 2 22 26 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1845 ordered_query2307 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0642 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 34 36 27 70 2 23 27 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query1977 ordered_query2439 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0671 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    36 34 27 2 1 26 34 40 1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query1979 ordered_query2305 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1074 (by decide +kernel) )) scalar065_13)

theorem coefficient_1460_1818 :
    rowColumnCheck integerGrams directData pair1460 1818 = true :=
  row_decoded_column integerGrams directData pair1460 pair1818 1818 pair_query1818.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair1818 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1460 pair1818 27 29 37 42 0 0 0 0 0 pair_query1460.permutations pair_query1818.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1460 pair1818 1460 1818 68 1 15 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1460 pair_query1818 holo_map068 holo_dim1 holo_nums1 entry_holo1_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    27 37 42 29 39 3 2 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1846 ordered_query2843 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 42 37 29 99 3 4 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1851 ordered_query2508 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 37 42 27 99 3 2 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1980 ordered_query2841 mixed_map099 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 42 37 27 39 3 4 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1985 ordered_query2506 mixed_map039
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) )) scalar065_10)

theorem coefficient_1460_1929 :
    rowColumnCheck integerGrams directData pair1460 1929 = true :=
  row_decoded_column integerGrams directData pair1460 pair1929 1929 pair_query1929.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair1929 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1460 pair1929 27 29 41 43 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1460.permutations
    pair_query1929.permutations (row_hnum_of_cached_queries integerGrams directData pair1460 pair1929 1460 1929 68 1 15 17 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1460 pair_query1929 holo_map068 holo_dim1 holo_nums1 entry_holo1_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 41 43 29 35 2 5 16 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1850 ordered_query2910 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0156 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 43 41 29 103 3 3 9 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1852 ordered_query2776 mixed_map103
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 41 43 27 103 3 4 10 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1984 ordered_query2908 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0082 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 43 41 27 35 2 7 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1986 ordered_query2774
    First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0210 (by decide +kernel) )) scalar065_12)

theorem coefficient_1460_2073 :
    rowColumnCheck integerGrams directData pair1460 2073 = true :=
  row_decoded_column integerGrams directData pair1460 pair2073 2073 pair_query2073.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair2073 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1460 pair2073 27 29 47 52 0 0 0 0 0 pair_query1460.permutations pair_query2073.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1460 pair2073 1460 2073 68 1 15 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1460 pair_query2073 holo_map068 holo_dim1 holo_nums1 entry_holo1_0308 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    27 47 52 29 55 3 2 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1856 ordered_query3513 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 52 47 29 115 3 4 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1861 ordered_query3178 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 47 52 27 115 3 2 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1990 ordered_query3511 mixed_map115 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 52 47 27 55 3 4 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1995 ordered_query3176 mixed_map055
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) )) scalar065_10)

theorem coefficient_1460_2144 :
    rowColumnCheck integerGrams directData pair1460 2144 = true :=
  row_decoded_column integerGrams directData pair1460 pair2144 2144 pair_query2144.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair2144 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1460 pair2144 27 29 51 53 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1460.permutations
    pair_query2144.permutations (row_hnum_of_cached_queries integerGrams directData pair1460 pair2144 1460 2144 68 1 15 18 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1460 pair_query2144 holo_map068 holo_dim1 holo_nums1 entry_holo1_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 51 53 29 51 2 5 16 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1860 ordered_query3580 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0156 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 53 51 29 119 3 3 9 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1862 ordered_query3446 mixed_map119
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 51 53 27 119 3 4 10 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1994 ordered_query3578 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0082 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 53 51 27 51 2 7 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1996 ordered_query3444
    First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0210 (by decide +kernel) )) scalar065_12)

theorem coefficient_1460_2228 :
    rowColumnCheck integerGrams directData pair1460 2228 = true :=
  row_decoded_column integerGrams directData pair1460 pair2228 2228 pair_query2228.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair2228 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1460 pair2228 27 29 57 62 0 0 0 0 0 pair_query1460.permutations pair_query2228.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1460 pair2228 1460 2228 68 1 15 9 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1460 pair_query2228 holo_map068 holo_dim1 holo_nums1 entry_holo1_0309 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    27 57 62 29 54 3 2 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1866 ordered_query4183 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 62 57 29 114 3 4 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1871 ordered_query3848 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 57 62 27 114 3 2 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2000 ordered_query4181
    First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 62 57 27 54 3 4 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2005 ordered_query3846 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) )) scalar065_10)

theorem coefficient_1460_2259 :
    rowColumnCheck integerGrams directData pair1460 2259 = true :=
  row_decoded_column integerGrams directData pair1460 pair2259 2259 pair_query2259.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair2259 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1460 pair2259 27 29 61 63 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1460.permutations
    pair_query2259.permutations (row_hnum_of_cached_queries integerGrams directData pair1460 pair2259 1460 2259 68 1 15 19 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1460 pair_query2259 holo_map068 holo_dim1 holo_nums1 entry_holo1_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 61 63 29 50 2 5 16 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1870 ordered_query4250 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0156 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 63 61 29 118 3 3 9 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1872 ordered_query4116
    First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 61 63 27 118 3 4 10 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2004 ordered_query4248 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 63 61 27 50 2 7 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2006
    ordered_query4114 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0210 (by decide +kernel) )) scalar065_12)

theorem coefficient_1461_0020 :
    rowColumnCheck integerGrams directData pair1461 20 = true :=
  row_decoded_column integerGrams directData pair1461 pair0020 20 pair_query0020.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1461 pair0020 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1461 pair0020 27 30 0 20 0 0 0 0 0 pair_query1461.permutations pair_query0020.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1461 pair0020 1461 20 6 2 11 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1461 pair_query0020 holo_map006 holo_dim2 holo_nums2 entry_holo2_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 0 20
    30 38 2 17 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1809 ordered_query1370 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0497 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 20 0 30 32 1 24 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1829 ordered_query0030 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0960 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 0 20 27 32 1 10 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2010 ordered_query1367
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0434 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 20 0 27 38 2 24 0 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2030 ordered_query0027 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0672 (by decide +kernel) )) scalar065_10)

theorem coefficient_1461_0274 :
    rowColumnCheck integerGrams directData pair1461 274 = true :=
  row_decoded_column integerGrams directData pair1461 pair0274 274 pair_query0274.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1461 pair0274 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1461 pair0274 27 30 4 16 0 0 0 0 0 pair_query1461.permutations pair_query0274.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1461 pair0274 1461 274 6 2 11 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1461 pair_query0274 holo_map006 holo_dim2 holo_nums2 entry_holo2_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 4
    16 30 34 1 14 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1813 ordered_query1102 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0580 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 16 4 30 36 2 21 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1825 ordered_query0298 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0589 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 4 16 27 36 2 10 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2014 ordered_query1099
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 16 4 27 34 1 30 4 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2026 ordered_query0295 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1204 (by decide +kernel) )) scalar065_10)

theorem coefficient_1461_0337 :
    rowColumnCheck integerGrams directData pair1461 337 = true :=
  row_decoded_column integerGrams directData pair1461 pair0337 337 pair_query0337.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1461 pair0337 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1461 pair0337 27 30 5 17 0 0 0 0 0 pair_query1461.permutations pair_query0337.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1461 pair0337 1461 337 6 2 11 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1461 pair_query0337 holo_map006 holo_dim2 holo_nums2 entry_holo2_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 5
    17 30 42 2 11 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1814 ordered_query1169 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0329 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 17 5 30 44 3 15 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1826 ordered_query0365 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 5 17 27 44 3 7 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2015 ordered_query1166 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 17 5 27 42 2 24 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2027 ordered_query0362 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0674 (by decide +kernel) )) scalar065_10)

theorem coefficient_1461_0399 :
    rowColumnCheck integerGrams directData pair1461 399 = true :=
  row_decoded_column integerGrams directData pair1461 pair0399 399 pair_query0399.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1461 pair0399 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1461 pair0399 27 30 6 18 0 0 0 0 0 pair_query1461.permutations pair_query0399.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1461 pair0399 1461 399 6 2 11 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1461 pair_query0399 holo_map006 holo_dim2 holo_nums2 entry_holo2_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 6
    18 30 170 2 11 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1815 ordered_query1236 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0329 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 18 6 30 172 3 15 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1827 ordered_query0432 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 6 18 27 172 3 7 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2016 ordered_query1233 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 18 6 27 170 2 24 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2028 ordered_query0429 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0674 (by decide +kernel) )) scalar065_10)

theorem coefficient_1461_0460 :
    rowColumnCheck integerGrams directData pair1461 460 = true :=
  row_decoded_column integerGrams directData pair1461 pair0460 460 pair_query0460.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1461 pair0460 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1461 pair0460 27 30 7 19 0 0 0 0 0 pair_query1461.permutations pair_query0460.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1461 pair0460 1461 460 6 2 11 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1461 pair_query0460 holo_map006 holo_dim2 holo_nums2 entry_holo2_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 7
    19 30 162 2 11 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1816 ordered_query1303 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0329 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 19 7 30 164 3 15 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1828 ordered_query0499 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 7 19 27 164 3 7 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2017 ordered_query1300 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 19 7 27 162 2 24 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2029 ordered_query0496 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0674 (by decide +kernel) )) scalar065_10)

theorem coefficient_1461_0522 :
    rowColumnCheck integerGrams directData pair1461 522 = true :=
  row_decoded_column integerGrams directData pair1461 pair0522 522 pair_query0522.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1461 pair0522 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1461 pair0522 27 30 8 22 181455657647865285794310501300 (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165) pair_query1461.permutations
    pair_query0522.permutations (row_hnum_of_cached_queries integerGrams directData pair1461 pair0522 1461 522 6 2 11 8 14 1 1 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query1461
    pair_query0522 holo_map006 holo_dim2 holo_nums2 entry_holo2_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 8 22 30 98 2 19 21 28 (-1) (-1) (-34242231940427512342629963675)
    (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query1817 ordered_query1504 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0553 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 22 8 30 100 2 22 1 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query1831 ordered_query0566
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0617 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 8 22 27 100 2 10 27 28 1 1
    (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query2018 ordered_query1501 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 22 8 27 98 2 24 8 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query2032
    ordered_query0563 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0680 (by decide +kernel) )) scalar056_03)

theorem coefficient_1461_0747 :
    rowColumnCheck integerGrams directData pair1461 747 = true :=
  row_decoded_column integerGrams directData pair1461 pair0747 747 pair_query0747.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1461 pair0747 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1461
    pair0747 27 30 12 21 (-181455657647865285794310501300) 34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165 pair_query1461.permutations pair_query0747.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1461 pair0747 1461 747 6 2 11 9 14 1 1 (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query1461 pair_query0747 holo_map006
    holo_dim2 holo_nums2 entry_holo2_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 12 21 30 102 2 18 21 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
    ordered_query1821 ordered_query1437 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0525 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 21 12 30 96 2 23 1 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query1830 ordered_query0834 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0645 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 12 21 27 96 2 10 26 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query2022
    ordered_query1434 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 21 12 27 102 2 24 9
    28 (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query2031 ordered_query0831 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0681
    (by decide +kernel) )) scalar056_08)

theorem coefficient_1461_1299 :
    rowColumnCheck integerGrams directData pair1461 1299 = true :=
  row_decoded_column integerGrams directData pair1461 pair1299 1299 pair_query1299.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1461 pair1299 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1461 pair1299 27 30 23 34 (-184442809528552495319483134050) 56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365 pair_query1461.permutations
    pair_query1299.permutations (row_hnum_of_cached_queries integerGrams directData pair1461 pair1299 1461 1299 6 2 11 10 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query1461
    pair_query1299 holo_map006 holo_dim2 holo_nums2 entry_holo2_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 23 34 30 4 1 15 16 40 1 1 56544334180757666293273558335 56544334180757666293273558335
    IntegerQuarticData.mixed1 ordered_query1832 ordered_query2308 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0616 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    34 23 30 2 1 24 20 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1843 ordered_query1571 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0980 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 23 34 27 2 1 30 34 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query2033 ordered_query2305 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1234 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 34 23 27 4 1 6 5 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query2044 ordered_query1568 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0245 (by decide +kernel) )) scalar056_09)

theorem coefficient_1461_1461 :
    rowColumnCheck integerGrams directData pair1461 1461 = true :=
  row_decoded_column integerGrams directData pair1461 pair1461 1461 pair_query1461.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1461 pair1461 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1461 pair1461 27 30 27 30 189990869593946265238772052675 (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980) pair_query1461.permutations
    pair_query1461.permutations (row_hnum_of_cached_queries integerGrams directData pair1461 pair1461 1461 1461 6 2 11 11 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query1461
    pair_query1461 holo_map006 holo_dim2 holo_nums2 entry_holo2_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 27 30 30 0 0 27 30 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query1836 ordered_query2040 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1839 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 27 30 27 30 6 2 21 21 28 1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query1839 ordered_query1839 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0609 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 27 30 27 6 2 24 24 28 1 1 63739462047788371925818057320 63739462047788371925818057320
    IntegerQuarticData.mixed2 ordered_query2037 ordered_query2037 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0696 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    30 27 27 0 0 30 27 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2040 ordered_query1836 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2037 (by decide +kernel) )) scalar056_14)

theorem coefficient_1461_1506 :
    rowColumnCheck integerGrams directData pair1461 1506 = true :=
  row_decoded_column integerGrams directData pair1461 pair1506 1506 pair_query1506.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1461 pair1506 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1461 pair1506 27 30 28 36 0 0 0 0 0 pair_query1461.permutations pair_query1506.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1461 pair1506 1461 1506 6 2 11 12 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1461 pair_query1506 holo_map006 holo_dim2 holo_nums2 entry_holo2_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    28 36 30 64 1 35 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1837 ordered_query2442 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1416 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 36 28 30 70 2 22 21 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1845 ordered_query1906 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0637 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 28 36 27 70 2 24 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2038 ordered_query2439 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0699 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 36 28 27 64 1 6 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2046 ordered_query1903 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0265 (by decide +kernel) )) scalar065_10)

theorem coefficient_1461_1543 :
    rowColumnCheck integerGrams directData pair1461 1543 = true :=
  row_decoded_column integerGrams directData pair1461 pair1543 1543 pair_query1543.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1461 pair1543 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1461 pair1543 27 30 29 35 0 0 0 0 0 pair_query1461.permutations pair_query1543.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1461 pair1543 1461 1543 6 2 11 13 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1461 pair_query1543 holo_map006 holo_dim2 holo_nums2 entry_holo2_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    29 35 30 68 1 25 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1838 ordered_query2375 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 35 29 30 66 2 23 21 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1844 ordered_query1973 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0665 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 29 35 27 66 2 24 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2039 ordered_query2372 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0698 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 35 29 27 68 1 6 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2045 ordered_query1970 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0275 (by decide +kernel) )) scalar065_10)

theorem coefficient_1461_1930 :
    rowColumnCheck integerGrams directData pair1461 1930 = true :=
  row_decoded_column integerGrams directData pair1461 pair1930 1930 pair_query1930.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1461 pair1930 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1461 pair1930 27 30 41 44 0 0 0 0 0 pair_query1461.permutations pair_query1930.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1461 pair1930 1461 1930 6 2 11 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1461 pair_query1930 holo_map006 holo_dim2 holo_nums2 entry_holo2_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 41
    44 30 35 2 5 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1850 ordered_query2978 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 44 41 30 37 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1853 ordered_query2777 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 41 44 27 37 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2051 ordered_query2975
    First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 44 41 27 35 2 9 14 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2054 ordered_query2774 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )) scalar065_10)

theorem coefficient_1461_2145 :
    rowColumnCheck integerGrams directData pair1461 2145 = true :=
  row_decoded_column integerGrams directData pair1461 pair2145 2145 pair_query2145.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1461 pair2145 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1461 pair2145 27 30 51 54 0 0 0 0 0 pair_query1461.permutations pair_query2145.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1461 pair2145 1461 2145 6 2 11 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1461 pair_query2145 holo_map006 holo_dim2 holo_nums2 entry_holo2_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 51
    54 30 51 2 5 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1860 ordered_query3648 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 54 51 30 53 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1863 ordered_query3447 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 51 54 27 53 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2061 ordered_query3645
    First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 54 51 27 51 2 9 14 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2064 ordered_query3444 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )) scalar065_10)

theorem coefficient_1461_2260 :
    rowColumnCheck integerGrams directData pair1461 2260 = true :=
  row_decoded_column integerGrams directData pair1461 pair2260 2260 pair_query2260.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1461 pair2260 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1461 pair2260 27 30 61 64 0 0 0 0 0 pair_query1461.permutations pair_query2260.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1461 pair2260 1461 2260 6 2 11 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1461 pair_query2260 holo_map006 holo_dim2 holo_nums2 entry_holo2_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 61
    64 30 50 2 5 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1870 ordered_query4318 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 64 61 30 52 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1873 ordered_query4117 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 61 64 27 52 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2071 ordered_query4315
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 64 61 27 50 2 9 14 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2074 ordered_query4114 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )) scalar065_10)

theorem coefficient_1462_0086 :
    rowColumnCheck integerGrams directData pair1462 86 = true :=
  row_decoded_column integerGrams directData pair1462 pair0086 86 pair_query0086.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1462 pair0086 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1462 pair0086 27 31 1 20 0 0 0 0 0 pair_query1462.permutations pair_query0086.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1462 pair0086 1462 86 14 3 8 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1462 pair_query0086 holo_map014 holo_dim3 holo_nums3 entry_holo3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 1 20
    31 46 3 11 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1810 ordered_query1371 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0213 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 20 1 31 32 1 24 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1829 ordered_query0098 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0961 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 1 20 27 32 1 11 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2078 ordered_query1367
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0474 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 20 1 27 46 3 16 0 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2097 ordered_query0094 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0288 (by decide +kernel) )) scalar065_10)

theorem coefficient_1462_0275 :
    rowColumnCheck integerGrams directData pair1462 275 = true :=
  row_decoded_column integerGrams directData pair1462 pair0275 275 pair_query0275.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1462 pair0275 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1462 pair0275 27 31 4 17 0 0 0 0 0 pair_query1462.permutations pair_query0275.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1462 pair0275 1462 275 14 3 8 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1462 pair_query0275 holo_map014 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 4 17
    31 34 1 14 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1813 ordered_query1170 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0581 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 17 4 31 44 3 15 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1826 ordered_query0299 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 4 17 27 44 3 8 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2081 ordered_query1166 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 17 4 27 34 1 31 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2094 ordered_query0295
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1244 (by decide +kernel) )) scalar065_10)

theorem coefficient_1462_0336 :
    rowColumnCheck integerGrams directData pair1462 336 = true :=
  row_decoded_column integerGrams directData pair1462 pair0336 336 pair_query0336.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1462 pair0336 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1462 pair0336 27 31 5 16 0 0 0 0 0 pair_query1462.permutations pair_query0336.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1462 pair0336 1462 336 14 3 8 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1462 pair_query0336 holo_map014 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 5 16
    31 42 2 11 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1814 ordered_query1103 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0328 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 16 5 31 36 2 21 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1825 ordered_query0366 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0590 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 5 16 27 36 2 11 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2082 ordered_query1099
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0332 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 16 5 27 42 2 25 2 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2093 ordered_query0362 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0702 (by decide +kernel) )) scalar065_10)

theorem coefficient_1462_0400 :
    rowColumnCheck integerGrams directData pair1462 400 = true :=
  row_decoded_column integerGrams directData pair1462 pair0400 400 pair_query0400.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1462 pair0400 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1462
    pair0400 27 31 6 19 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1462.permutations pair_query0400.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1462 pair0400 1462 400 14 3 8 3 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1462 pair_query0400 holo_map014
    holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 6 19 31 170 2 11 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1815 ordered_query1304 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0331 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 19 6 31 164 3 15 3 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1828 ordered_query0433 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0273
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 6 19 27 164 3 10 16 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2083 ordered_query1300
    mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 19 6 27 170 2 26 2 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2096 ordered_query0429 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0730 (by decide +kernel) )) scalar056_06)

theorem coefficient_1462_0459 :
    rowColumnCheck integerGrams directData pair1462 459 = true :=
  row_decoded_column integerGrams directData pair1462 pair0459 459 pair_query0459.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1462 pair0459 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1462 pair0459 27 31 7 18 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1462.permutations
    pair_query0459.permutations (row_hnum_of_cached_queries integerGrams directData pair1462 pair0459 1462 459 14 3 8 4 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1462
    pair_query0459 holo_map014 holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 7 18 31 162 2 11 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1816 ordered_query1237 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0330 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    18 7 31 172 3 15 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1827 ordered_query0500 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 7 18 27 172 3 9 16 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2084 ordered_query1233 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    18 7 27 162 2 27 2 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2095 ordered_query0496 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0758 (by decide +kernel) )) scalar056_02)

theorem coefficient_1462_0580 :
    rowColumnCheck integerGrams directData pair1462 580 = true :=
  row_decoded_column integerGrams directData pair1462 pair0580 580 pair_query0580.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1462 pair0580 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1462 pair0580 27 31 9 22 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1462.permutations
    pair_query0580.permutations (row_hnum_of_cached_queries integerGrams directData pair1462 pair0580 1462 580 14 3 8 5 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1462
    pair_query0580 holo_map014 holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 9 22 31 106 3 13 15 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1818 ordered_query1505 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0249 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 22 9 31 100 2 22 2 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1831 ordered_query0634
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0618 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 9 22 27 100 2 11 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2086 ordered_query1501 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0335 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 22 9 27 106 3 16 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2099
    ordered_query0630 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0293 (by decide +kernel) )) scalar056_01)

theorem coefficient_1462_0801 :
    rowColumnCheck integerGrams directData pair1462 801 = true :=
  row_decoded_column integerGrams directData pair1462 pair0801 801 pair_query0801.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1462 pair0801 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1462
    pair0801 27 31 13 21 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1462.permutations pair_query0801.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1462 pair0801 1462 801 14 3 8 6 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1462 pair_query0801 holo_map014
    holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 13 21 31 110 3 12 15 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query1822 ordered_query1438 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 21 13 31 96 2 23 2 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1830 ordered_query0902 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0646 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 13 21 27 96 2 11 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2090
    ordered_query1434 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0334 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 21 13 27 110 3 16 6
    18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2098 ordered_query0898 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0294
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1462_1342 :
    rowColumnCheck integerGrams directData pair1462 1342 = true :=
  row_decoded_column integerGrams directData pair1462 pair1342 1342 pair_query1342.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1462 pair1342 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1462
    pair1342 27 31 24 34 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1462.permutations pair_query1342.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1462 pair1342 1462 1342 14 3 8 7 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1462 pair_query1342 holo_map014
    holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 24 34 31 12 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query1833 ordered_query2309 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 34 24 31 2 1 24 21 40 1 1
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1843 ordered_query1639 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0981 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 24 34 27 2 1 31 34 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2101
    ordered_query2305 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 34 24 27 12 2 4 3 28
    1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2111 ordered_query1635 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0115
    (by decide +kernel) )) scalar056_07)

theorem coefficient_1462_1462 :
    rowColumnCheck integerGrams directData pair1462 1462 = true :=
  row_decoded_column integerGrams directData pair1462 pair1462 1462 pair_query1462.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1462 pair1462 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1462
    pair1462 27 31 27 31 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1462.permutations pair_query1462.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1462 pair1462 1462 1462 14 3 8 8 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1462 pair_query1462 holo_map014
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 27 31 31 0 0 27 31 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1836 ordered_query2108 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1840 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 31
    27 31 14 3 15 15 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1840 ordered_query1840 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 27 31 27 14 3 16 16 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2104
    ordered_query2104 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 27 27 0 0 31 27 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2108 ordered_query1836 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2104 (by decide +kernel) )) scalar056_13)

theorem coefficient_1463_0151 :
    rowColumnCheck integerGrams directData pair1463 151 = true :=
  row_decoded_column integerGrams directData pair1463 pair0151 151 pair_query0151.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1463 pair0151 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1463 pair0151 27 32 2 20 0 0 0 0 0 pair_query1463.permutations pair_query0151.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1463 pair0151 1463 151 142 3 8 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1463 pair_query0151 holo_map142 holo_dim3 holo_nums3 entry_holo3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 2
    20 32 174 3 11 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1811 ordered_query1372 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0213 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 20 2 32 32 1 24 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1829 ordered_query0166 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0962 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 2 20 27 32 1 12 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2146 ordered_query1367
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 20 2 27 174 3 16 0 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2164 ordered_query0161 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0288 (by decide +kernel) )) scalar065_10)

theorem coefficient_1463_0276 :
    rowColumnCheck integerGrams directData pair1463 276 = true :=
  row_decoded_column integerGrams directData pair1463 pair0276 276 pair_query0276.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1463 pair0276 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1463 pair0276 27 32 4 18 0 0 0 0 0 pair_query1463.permutations pair_query0276.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1463 pair0276 1463 276 142 3 8 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1463 pair_query0276 holo_map142 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 4
    18 32 34 1 14 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1813 ordered_query1238 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0582 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 18 4 32 172 3 15 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1827 ordered_query0300 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 4 18 27 172 3 8 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2148 ordered_query1233 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 18 4 27 34 1 32 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2162 ordered_query0295
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1284 (by decide +kernel) )) scalar065_10)

theorem coefficient_1463_0339 :
    rowColumnCheck integerGrams directData pair1463 339 = true :=
  row_decoded_column integerGrams directData pair1463 pair0339 339 pair_query0339.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1463 pair0339 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1463 pair0339 27 32 5 19 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1463.permutations
    pair_query0339.permutations (row_hnum_of_cached_queries integerGrams directData pair1463 pair0339 1463 339 142 3 8 3 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1463
    pair_query0339 holo_map142 holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 5 19 32 42 2 11 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1814 ordered_query1305 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0331 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    19 5 32 164 3 15 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1828 ordered_query0367 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 5 19 27 164 3 9 16 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2149 ordered_query1300 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    19 5 27 42 2 26 2 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2163 ordered_query0362 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0730 (by decide +kernel) )) scalar056_02)

theorem coefficient_1463_0397 :
    rowColumnCheck integerGrams directData pair1463 397 = true :=
  row_decoded_column integerGrams directData pair1463 pair0397 397 pair_query0397.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1463 pair0397 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1463 pair0397 27 32 6 16 0 0 0 0 0 pair_query1463.permutations pair_query0397.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1463 pair0397 1463 397 142 3 8 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1463 pair_query0397 holo_map142 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 6
    16 32 170 2 11 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1815 ordered_query1104 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0328 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 16 6 32 36 2 21 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1825 ordered_query0434 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0591 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 6 16 27 36 2 12 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2150 ordered_query1099
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0360 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 16 6 27 170 2 25 2 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2160 ordered_query0429 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0702 (by decide +kernel) )) scalar065_10)

theorem coefficient_1463_0458 :
    rowColumnCheck integerGrams directData pair1463 458 = true :=
  row_decoded_column integerGrams directData pair1463 pair0458 458 pair_query0458.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1463 pair0458 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1463
    pair0458 27 32 7 17 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1463.permutations pair_query0458.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1463 pair0458 1463 458 142 3 8 4 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1463 pair_query0458 holo_map142
    holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 7 17 32 162 2 11 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1816 ordered_query1171 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0331 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 17 7 32 44 3 15 4 18 (-1)
    1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1826 ordered_query0501 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0274
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 7 17 27 44 3 9 16 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2151 ordered_query1166
    mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 17 7 27 162 2 26 2 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2161 ordered_query0496 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0730 (by decide +kernel) )) scalar056_06)

theorem coefficient_1463_0637 :
    rowColumnCheck integerGrams directData pair1463 637 = true :=
  row_decoded_column integerGrams directData pair1463 pair0637 637 pair_query0637.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1463 pair0637 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1463 pair0637 27 32 10 22 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1463.permutations
    pair_query0637.permutations (row_hnum_of_cached_queries integerGrams directData pair1463 pair0637 1463 637 142 3 8 5 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1463
    pair_query0637 holo_map142 holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 10 22 32 234 3 13 15 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1819 ordered_query1506 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0249 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 22 10 32 100 2 22 3 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1831 ordered_query0702
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0619 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 10 22 27 100 2 12 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2154 ordered_query1501 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0363 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 22 10 27 234 3 16 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
    ordered_query2166 ordered_query0697 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0293 (by decide +kernel) )) scalar056_01)

theorem coefficient_1463_0854 :
    rowColumnCheck integerGrams directData pair1463 854 = true :=
  row_decoded_column integerGrams directData pair1463 pair0854 854 pair_query0854.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1463 pair0854 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1463
    pair0854 27 32 14 21 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1463.permutations pair_query0854.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1463 pair0854 1463 854 142 3 8 6 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1463 pair_query0854 holo_map142
    holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 14 21 32 238 3 12 15 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query1823 ordered_query1439 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 21 14 32 96 2 23 3 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1830 ordered_query0970 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0647 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 14 21 27 96 2 12 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2158
    ordered_query1434 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0362 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 21 14 27 238 3 16 6
    18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2165 ordered_query0965 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0294
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1463_1384 :
    rowColumnCheck integerGrams directData pair1463 1384 = true :=
  row_decoded_column integerGrams directData pair1463 pair1384 1384 pair_query1384.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1463 pair1384 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1463
    pair1384 27 32 25 34 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1463.permutations pair_query1384.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1463 pair1384 1463 1384 142 3 8 7 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1463 pair_query1384 holo_map142
    holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 25 34 32 140 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query1834 ordered_query2310 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 34 25 32 2 1 24 22 40 1 1
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1843 ordered_query1707 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0982 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 25 34 27 2 1 32 34 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2169
    ordered_query2305 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 34 25 27 140 2 4 3 28
    1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2178 ordered_query1702 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0115
    (by decide +kernel) )) scalar056_07)

theorem coefficient_1463_1463 :
    rowColumnCheck integerGrams directData pair1463 1463 = true :=
  row_decoded_column integerGrams directData pair1463 pair1463 1463 pair_query1463.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1463 pair1463 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1463
    pair1463 27 32 27 32 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1463.permutations pair_query1463.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1463 pair1463 1463 1463 142 3 8 8 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1463 pair_query1463 holo_map142
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 27 32 32 0 0 27 32 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1836 ordered_query2176 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1841 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 32
    27 32 142 3 15 15 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1841 ordered_query1841 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 27 32 27 142 3 16 16 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2171
    ordered_query2171 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 32 27 27 0 0 32 27 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2176 ordered_query1836 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2171 (by decide +kernel) )) scalar056_13)

theorem coefficient_1464_0215 :
    rowColumnCheck integerGrams directData pair1464 215 = true :=
  row_decoded_column integerGrams directData pair1464 pair0215 215 pair_query0215.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1464 pair0215 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1464 pair0215 27 33 3 20 0 0 0 0 0 pair_query1464.permutations pair_query0215.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1464 pair0215 1464 215 134 3 8 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1464 pair_query0215 holo_map134 holo_dim3 holo_nums3 entry_holo3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 3
    20 33 166 3 11 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1812 ordered_query1373 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0213 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 20 3 33 32 1 24 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1829 ordered_query0234 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0963 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 3 20 27 32 1 13 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2214 ordered_query1367
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0554 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 20 3 27 166 3 16 0 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2231 ordered_query0228 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0288 (by decide +kernel) )) scalar065_10)

theorem coefficient_1464_0277 :
    rowColumnCheck integerGrams directData pair1464 277 = true :=
  row_decoded_column integerGrams directData pair1464 pair0277 277 pair_query0277.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1464 pair0277 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1464 pair0277 27 33 4 19 0 0 0 0 0 pair_query1464.permutations pair_query0277.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1464 pair0277 1464 277 134 3 8 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1464 pair_query0277 holo_map134 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 4
    19 33 34 1 14 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1813 ordered_query1306 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0583 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 19 4 33 164 3 15 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1828 ordered_query0301 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 4 19 27 164 3 8 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2215 ordered_query1300 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 19 4 27 34 1 33 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2230 ordered_query0295
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1324 (by decide +kernel) )) scalar065_10)

theorem coefficient_1464_0338 :
    rowColumnCheck integerGrams directData pair1464 338 = true :=
  row_decoded_column integerGrams directData pair1464 pair0338 338 pair_query0338.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1464 pair0338 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1464
    pair0338 27 33 5 18 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1464.permutations pair_query0338.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1464 pair0338 1464 338 134 3 8 4 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1464 pair_query0338 holo_map134
    holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 5 18 33 42 2 11 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1814 ordered_query1239 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0330 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 18 5 33 172 3 15 3 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1827 ordered_query0368 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0273
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 5 18 27 172 3 10 16 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2216 ordered_query1233
    mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 18 5 27 42 2 27 2 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2229 ordered_query0362 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0758 (by decide +kernel) )) scalar056_06)

theorem coefficient_1464_0398 :
    rowColumnCheck integerGrams directData pair1464 398 = true :=
  row_decoded_column integerGrams directData pair1464 pair0398 398 pair_query0398.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1464 pair0398 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1464 pair0398 27 33 6 17 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1464.permutations
    pair_query0398.permutations (row_hnum_of_cached_queries integerGrams directData pair1464 pair0398 1464 398 134 3 8 3 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1464
    pair_query0398 holo_map134 holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 6 17 33 170 2 11 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1815 ordered_query1172 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0330 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    17 6 33 44 3 15 3 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1826 ordered_query0435 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 6 17 27 44 3 10 16 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2217
    ordered_query1166 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 17 6 27 170 2 27 2 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2228 ordered_query0429 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0758
    (by decide +kernel) )) scalar056_02)

theorem coefficient_1464_0457 :
    rowColumnCheck integerGrams directData pair1464 457 = true :=
  row_decoded_column integerGrams directData pair1464 pair0457 457 pair_query0457.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1464 pair0457 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1464 pair0457 27 33 7 16 0 0 0 0 0 pair_query1464.permutations pair_query0457.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1464 pair0457 1464 457 134 3 8 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1464 pair_query0457 holo_map134 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 7
    16 33 162 2 11 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1816 ordered_query1105 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0328 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 16 7 33 36 2 21 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1825 ordered_query0502 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0592 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 7 16 27 36 2 13 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2218 ordered_query1099
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0388 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 16 7 27 162 2 25 2 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2227 ordered_query0496 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0702 (by decide +kernel) )) scalar065_10)

theorem coefficient_1464_0693 :
    rowColumnCheck integerGrams directData pair1464 693 = true :=
  row_decoded_column integerGrams directData pair1464 pair0693 693 pair_query0693.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1464 pair0693 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1464 pair0693 27 33 11 22 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1464.permutations
    pair_query0693.permutations (row_hnum_of_cached_queries integerGrams directData pair1464 pair0693 1464 693 134 3 8 5 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1464
    pair_query0693 holo_map134 holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 11 22 33 226 3 13 15 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1820 ordered_query1507 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0249 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 22 11 33 100 2 22 4 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1831 ordered_query0770
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0620 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 11 22 27 100 2 13 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2222 ordered_query1501 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0391 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 22 11 27 226 3 16 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
    ordered_query2233 ordered_query0764 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0293 (by decide +kernel) )) scalar056_01)

theorem coefficient_1464_0906 :
    rowColumnCheck integerGrams directData pair1464 906 = true :=
  row_decoded_column integerGrams directData pair1464 pair0906 906 pair_query0906.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1464 pair0906 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1464
    pair0906 27 33 15 21 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1464.permutations pair_query0906.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1464 pair0906 1464 906 134 3 8 6 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1464 pair_query0906 holo_map134
    holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 15 21 33 230 3 12 15 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query1824 ordered_query1440 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 21 15 33 96 2 23 4 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1830 ordered_query1038 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0648 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 15 21 27 96 2 13 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2226
    ordered_query1434 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0390 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 21 15 27 230 3 16 6
    18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2232 ordered_query1032 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0294
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1464_1425 :
    rowColumnCheck integerGrams directData pair1464 1425 = true :=
  row_decoded_column integerGrams directData pair1464 pair1425 1425 pair_query1425.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1464 pair1425 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1464
    pair1425 27 33 26 34 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1464.permutations pair_query1425.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1464 pair1425 1464 1425 134 3 8 7 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1464 pair_query1425 holo_map134
    holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 26 34 33 132 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query1835 ordered_query2311 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 34 26 33 2 1 24 23 40 1 1
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1843 ordered_query1775 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0983 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 26 34 27 2 1 33 34 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2237
    ordered_query2305 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 34 26 27 132 2 4 3 28
    1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2245 ordered_query1769 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0115
    (by decide +kernel) )) scalar056_07)

theorem coefficient_1464_1464 :
    rowColumnCheck integerGrams directData pair1464 1464 = true :=
  row_decoded_column integerGrams directData pair1464 pair1464 1464 pair_query1464.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1464 pair1464 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1464
    pair1464 27 33 27 33 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1464.permutations pair_query1464.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1464 pair1464 1464 1464 134 3 8 8 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1464 pair_query1464 holo_map134
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 27 33 33 0 0 27 33 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1836 ordered_query2244 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1842 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 33
    27 33 134 3 15 15 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1842 ordered_query1842 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 27 33 27 134 3 16 16 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2238
    ordered_query2238 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 33 27 27 0 0 33 27 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2244 ordered_query1836 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2238 (by decide +kernel) )) scalar056_13)

theorem coefficient_1465_0016 :
    rowColumnCheck integerGrams directData pair1465 16 = true :=
  row_decoded_column integerGrams directData pair1465 pair0016 16 pair_query0016.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1465 pair0016 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1465 pair0016 27 34 0 16 0 0 0 0 0 pair_query1465.permutations pair_query0016.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1465 pair0016 1465 16 2 1 14 0 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1465 pair_query0016 holo_map002 holo_dim1 holo_nums1 entry_holo1_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 0 16
    34 38 2 17 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1809 ordered_query1106 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0496 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 16 0 34 36 2 21 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1825 ordered_query0034 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0588 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 0 16 27 36 2 17 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2278 ordered_query1099
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0500 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 16 0 27 38 2 25 0 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2294 ordered_query0027 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0700 (by decide +kernel) )) scalar065_10)

theorem coefficient_1465_0083 :
    rowColumnCheck integerGrams directData pair1465 83 = true :=
  row_decoded_column integerGrams directData pair1465 pair0083 83 pair_query0083.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1465 pair0083 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1465 pair0083 27 34 1 17 0 0 0 0 0 pair_query1465.permutations pair_query0083.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1465 pair0083 1465 83 2 1 14 1 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1465 pair_query0083 holo_map002 holo_dim1 holo_nums1 entry_holo1_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 1 17
    34 46 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1810 ordered_query1173 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 17 1 34 44 3 15 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1826 ordered_query0101 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 1 17 27 44 3 11 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2279 ordered_query1166 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 17 1 27 46 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2295 ordered_query0094 mixed_map046
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_1465_0149 :
    rowColumnCheck integerGrams directData pair1465 149 = true :=
  row_decoded_column integerGrams directData pair1465 pair0149 149 pair_query0149.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1465 pair0149 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1465 pair0149 27 34 2 18 0 0 0 0 0 pair_query1465.permutations pair_query0149.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1465 pair0149 1465 149 2 1 14 2 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1465 pair_query0149 holo_map002 holo_dim1 holo_nums1 entry_holo1_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 2
    18 34 174 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1811 ordered_query1240 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 18 2 34 172 3 15 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1827 ordered_query0168 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 2 18 27 172 3 11 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2280 ordered_query1233 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 18 2 27 174 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2296 ordered_query0161 mixed_map174
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_1465_0214 :
    rowColumnCheck integerGrams directData pair1465 214 = true :=
  row_decoded_column integerGrams directData pair1465 pair0214 214 pair_query0214.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1465 pair0214 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1465 pair0214 27 34 3 19 0 0 0 0 0 pair_query1465.permutations pair_query0214.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1465 pair0214 1465 214 2 1 14 3 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1465 pair_query0214 holo_map002 holo_dim1 holo_nums1 entry_holo1_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 3
    19 34 166 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1812 ordered_query1307 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 19 3 34 164 3 15 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1828 ordered_query0235 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 3 19 27 164 3 11 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2281 ordered_query1300 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 19 3 27 166 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2297 ordered_query0228 mixed_map166
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_1465_0278 :
    rowColumnCheck integerGrams directData pair1465 278 = true :=
  row_decoded_column integerGrams directData pair1465 pair0278 278 pair_query0278.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1465 pair0278 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1465 pair0278 27 34 4 20 0 0 0 0 0 pair_query1465.permutations pair_query0278.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1465 pair0278 1465 278 2 1 14 4 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1465 pair_query0278 holo_map002 holo_dim1 holo_nums1 entry_holo1_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 4
    20 34 34 1 14 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1813 ordered_query1374 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0584 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 20 4 34 32 1 24 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1829 ordered_query0302 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0964 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 4 20 27 32 1 14 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2282 ordered_query1367
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0594 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 20 4 27 34 1 34 4 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2298 ordered_query0295 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1364 (by decide +kernel) )) scalar065_10)

theorem coefficient_1465_0521 :
    rowColumnCheck integerGrams directData pair1465 521 = true :=
  row_decoded_column integerGrams directData pair1465 pair0521 521 pair_query0521.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1465 pair0521 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1465 pair0521 27 34 8 21 0 0 0 0 0 pair_query1465.permutations pair_query0521.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1465 pair0521 1465 521 2 1 14 5 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1465 pair_query0521 holo_map002 holo_dim1 holo_nums1 entry_holo1_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 8
    21 34 98 2 19 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1817 ordered_query1441 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0554 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 21 8 34 96 2 23 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1830 ordered_query0570 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0652 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 8 21 27 96 2 19 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2286 ordered_query1434
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0558 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 21 8 27 98 2 27 8 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2299 ordered_query0563 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0764 (by decide +kernel) )) scalar065_10)

theorem coefficient_1465_0748 :
    rowColumnCheck integerGrams directData pair1465 748 = true :=
  row_decoded_column integerGrams directData pair1465 pair0748 748 pair_query0748.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1465 pair0748 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1465 pair0748 27 34 12 22 0 0 0 0 0 pair_query1465.permutations pair_query0748.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1465 pair0748 1465 748 2 1 14 6 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1465 pair_query0748 holo_map002 holo_dim1 holo_nums1 entry_holo1_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 12
    22 34 102 2 18 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1821 ordered_query1508 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0527 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 22 12 34 100 2 22 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1831 ordered_query0838 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0625 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 12 22 27 100 2 18 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2290 ordered_query1501
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0531 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 22 12 27 102 2 26 9 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2300 ordered_query0831 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0737 (by decide +kernel) )) scalar065_10)

theorem coefficient_1465_1295 :
    rowColumnCheck integerGrams directData pair1465 1295 = true :=
  row_decoded_column integerGrams directData pair1465 pair1295 1295 pair_query1295.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1465 pair1295 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1465 pair1295 27 34 23 30 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query1465.permutations
    pair_query1295.permutations (row_hnum_of_cached_queries integerGrams directData pair1465 pair1295 1465 1295 2 1 14 10 20 1 1 (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1 pair_query1465
    pair_query1295 holo_map002 holo_dim1 holo_nums1 entry_holo1_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 23 30 34 4 1 15 6 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180)
    IntegerQuarticData.mixed1 ordered_query1832 ordered_query2044 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0606 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    30 23 34 6 2 21 20 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query1839 ordered_query1575 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0608 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 23 30 27 6 2 25 24 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query2301
    ordered_query2037 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0724 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 30 23 27 4 1 16 5 40 1 1
    (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query2308 ordered_query1568 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0645
    (by decide +kernel) )) scalar065_11)

theorem coefficient_1465_1339 :
    rowColumnCheck integerGrams directData pair1465 1339 = true :=
  row_decoded_column integerGrams directData pair1465 pair1339 1339 pair_query1339.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1465 pair1339 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1465 pair1339 27 34 24 31 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1465.permutations
    pair_query1339.permutations (row_hnum_of_cached_queries integerGrams directData pair1465 pair1339 1465 1339 2 1 14 11 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query1465
    pair_query1339 holo_map002 holo_dim1 holo_nums1 entry_holo1_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 24 31 34 12 2 12 4 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query1833 ordered_query2111 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0340 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    31 24 34 14 3 15 14 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1840 ordered_query1642 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 24 31 27 14 3 17 16 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2302
    ordered_query2104 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 31 24 27 12 2 13 3 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2309 ordered_query1635 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0367
    (by decide +kernel) )) scalar065_12)

theorem coefficient_1465_1382 :
    rowColumnCheck integerGrams directData pair1465 1382 = true :=
  row_decoded_column integerGrams directData pair1465 pair1382 1382 pair_query1382.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1465 pair1382 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1465 pair1382 27 34 25 32 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1465.permutations
    pair_query1382.permutations (row_hnum_of_cached_queries integerGrams directData pair1465 pair1382 1465 1382 2 1 14 12 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query1465
    pair_query1382 holo_map002 holo_dim1 holo_nums1 entry_holo1_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 25 32 34 140 2 12 4 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query1834 ordered_query2178 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0340 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    32 25 34 142 3 15 14 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1841 ordered_query1709 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 25 32 27 142 3 17 16 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2303
    ordered_query2171 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 32 25 27 140 2 13 3 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2310 ordered_query1702 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0367
    (by decide +kernel) )) scalar065_12)

theorem coefficient_1465_1424 :
    rowColumnCheck integerGrams directData pair1465 1424 = true :=
  row_decoded_column integerGrams directData pair1465 pair1424 1424 pair_query1424.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1465 pair1424 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1465 pair1424 27 34 26 33 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1465.permutations
    pair_query1424.permutations (row_hnum_of_cached_queries integerGrams directData pair1465 pair1424 1465 1424 2 1 14 13 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query1465
    pair_query1424 holo_map002 holo_dim1 holo_nums1 entry_holo1_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 26 33 34 132 2 12 4 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query1835 ordered_query2245 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0340 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    33 26 34 134 3 15 14 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1842 ordered_query1776 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 26 33 27 134 3 17 16 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2304
    ordered_query2238 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 33 26 27 132 2 13 3 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2311 ordered_query1769 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0367
    (by decide +kernel) )) scalar065_12)

theorem coefficient_1465_1465 :
    rowColumnCheck integerGrams directData pair1465 1465 = true :=
  row_decoded_column integerGrams directData pair1465 pair1465 1465 pair_query1465.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1465 pair1465 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1465
    pair1465 27 34 27 34 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query1465.permutations pair_query1465.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1465 pair1465 1465 1465 2 1 14 14 20 1 1 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query1465 pair_query1465 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 27 34 34 0 0 27 34 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query1836 ordered_query2312 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1843 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 34
    27 34 2 1 24 24 40 1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query1843 ordered_query1843 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0984 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 27 34 27 2 1 34 34 40 1 1 80945875116432414154665679080 80945875116432414154665679080
    IntegerQuarticData.mixed1 ordered_query2305 ordered_query2305 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1394 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 34 34 27 27 0 0 34 27 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query2312 ordered_query1836 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2305 (by decide +kernel) )) scalar065_14)

theorem coefficient_1465_1505 :
    rowColumnCheck integerGrams directData pair1465 1505 = true :=
  row_decoded_column integerGrams directData pair1465 pair1505 1505 pair_query1505.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1465 pair1505 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1465 pair1505 27 34 28 35 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1465.permutations
    pair_query1505.permutations (row_hnum_of_cached_queries integerGrams directData pair1465 pair1505 1465 1505 2 1 14 15 20 1 1 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1465
    pair_query1505 holo_map002 holo_dim1 holo_nums1 entry_holo1_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 28 35 34 64 1 35 26 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1837 ordered_query2379 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1426 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    35 28 34 66 2 23 22 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1844 ordered_query1910 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0666 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 28 35 27 66 2 27 26 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query2306 ordered_query2372 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0782 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34
    35 28 27 64 1 36 25 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query2313 ordered_query1903 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1465 (by decide +kernel) )) scalar065_13)

theorem coefficient_1465_1544 :
    rowColumnCheck integerGrams directData pair1465 1544 = true :=
  row_decoded_column integerGrams directData pair1465 pair1544 1544 pair_query1544.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1465 pair1544 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1465 pair1544 27 34 29 36 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1465.permutations
    pair_query1544.permutations (row_hnum_of_cached_queries integerGrams directData pair1465 pair1544 1465 1544 2 1 14 16 20 1 1 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1465
    pair_query1544 holo_map002 holo_dim1 holo_nums1 entry_holo1_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 29 36 34 68 1 25 36 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1838 ordered_query2446 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    36 29 34 70 2 22 23 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1845 ordered_query1977 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0639 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 29 36 27 70 2 26 27 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query2307 ordered_query2439 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0755 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34
    36 29 27 68 1 26 35 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query2314 ordered_query1970 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1075 (by decide +kernel) )) scalar065_13)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
