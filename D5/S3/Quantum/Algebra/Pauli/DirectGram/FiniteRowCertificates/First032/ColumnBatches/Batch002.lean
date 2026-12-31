/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First032/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First032/ColumnBatches/Batch002.coefficient_1648_2275
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1648_2275 :
    rowColumnCheck integerGrams directData pair1648 2275 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair2275
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair2275
      32 32 65 65 234991000459037721666828060
      23630461384664711678333171940
      pair_query1648.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair2275
        1648 2275 0 0 32 65 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 65 65 32
        154 3 6 12 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2209 ordered_query4387
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1648_2277 :
    rowColumnCheck integerGrams directData pair1648 2277 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair2277
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair2277
      32 32 66 66 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1648.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair2277
        1648 2277 0 0 32 66 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 66 66 32
        152 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2210 ordered_query4454
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1649_0001 :
    rowColumnCheck integerGrams directData pair1649 1 = true := by
  apply row_decoded_column integerGrams directData pair1649 pair0001
    1 pair_query0001.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1649 pair0001
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1649 pair0001
      32 33 0 1 0
      0 0 0 0
      pair_query1649.permutations pair_query0001.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1649 pair0001
        1649 1 8 1 16 0 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1649 pair_query0001
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 0 1 33
        168 2 17 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2144 ordered_query0100
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 1 0 33
        160 2 18 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2145 ordered_query0033
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 0 1 32
        160 2 17 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2211 ordered_query0099
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 1 0 32
        168 2 19 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2212 ordered_query0032
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0532 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1649_0134 :
    rowColumnCheck integerGrams directData pair1649 134 = true := by
  apply row_decoded_column integerGrams directData pair1649 pair0134
    134 pair_query0134.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1649 pair0134
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1649 pair0134
      32 33 2 3 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1649.permutations pair_query0134.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1649 pair0134
        1649 134 8 1 16 10 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1649 pair_query0134
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0330 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 2 3 33
        32 1 12 3 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query2146 ordered_query0234
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0483 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 3 2 33
        40 2 18 8 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query2147 ordered_query0167
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 2 3 32
        40 2 19 9 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query2213 ordered_query0233
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 3 2 32
        32 1 13 2 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query2214 ordered_query0166
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0522 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_1649_0263 :
    rowColumnCheck integerGrams directData pair1649 263 = true := by
  apply row_decoded_column integerGrams directData pair1649 pair0263
    263 pair_query0263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1649 pair0263
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1649 pair0263
      32 33 4 5 0
      0 0 0 0
      pair_query1649.permutations pair_query0263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1649 pair0263
        1649 263 8 1 16 1 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1649 pair_query0263
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 4 5 33
        172 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2148 ordered_query0368
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 5 4 33
        164 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2149 ordered_query0301
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 4 5 32
        164 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2215 ordered_query0367
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 5 4 32
        172 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2216 ordered_query0300
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1649_0388 :
    rowColumnCheck integerGrams directData pair1649 388 = true := by
  apply row_decoded_column integerGrams directData pair1649 pair0388
    388 pair_query0388.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1649 pair0388
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1649 pair0388
      32 33 6 7 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1649.permutations pair_query0388.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1649 pair0388
        1649 388 8 1 16 11 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1649 pair_query0388
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0331 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 6 7 33
        36 2 12 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2150 ordered_query0502
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 7 6 33
        44 3 9 3 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2151 ordered_query0435
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 6 7 32
        44 3 10 4 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2217 ordered_query0501
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 7 6 32
        36 2 13 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2218 ordered_query0434
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0367 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1649_0509 :
    rowColumnCheck integerGrams directData pair1649 509 = true := by
  apply row_decoded_column integerGrams directData pair1649 pair0509
    509 pair_query0509.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1649 pair0509
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1649 pair0509
      32 33 8 9 0
      0 0 0 0
      pair_query1649.permutations pair_query0509.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1649 pair0509
        1649 509 8 1 16 2 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1649 pair_query0509
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 8 9 33
        236 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2152 ordered_query0636
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 9 8 33
        228 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2153 ordered_query0569
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 8 9 32
        228 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2219 ordered_query0635
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 9 8 32
        236 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2220 ordered_query0568
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1649_0626 :
    rowColumnCheck integerGrams directData pair1649 626 = true := by
  apply row_decoded_column integerGrams directData pair1649 pair0626
    626 pair_query0626.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1649 pair0626
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1649 pair0626
      32 33 10 11 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1649.permutations pair_query0626.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1649 pair0626
        1649 626 8 1 16 12 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1649 pair_query0626
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0332 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 10 11 33
        100 2 12 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2154 ordered_query0770
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 11 10 33
        108 3 9 3 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2155 ordered_query0703
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 10 11 32
        108 3 10 4 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2221 ordered_query0769
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 11 10 32
        100 2 13 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2222 ordered_query0702
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0367 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1649_0739 :
    rowColumnCheck integerGrams directData pair1649 739 = true := by
  apply row_decoded_column integerGrams directData pair1649 pair0739
    739 pair_query0739.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1649 pair0739
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1649 pair0739
      32 33 12 13 0
      0 0 0 0
      pair_query1649.permutations pair_query0739.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1649 pair0739
        1649 739 8 1 16 3 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1649 pair_query0739
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 12 13 33
        232 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2156 ordered_query0904
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 13 12 33
        224 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2157 ordered_query0837
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 12 13 32
        224 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2223 ordered_query0903
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 13 12 32
        232 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2224 ordered_query0836
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1649_0848 :
    rowColumnCheck integerGrams directData pair1649 848 = true := by
  apply row_decoded_column integerGrams directData pair1649 pair0848
    848 pair_query0848.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1649 pair0848
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1649 pair0848
      32 33 14 15 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1649.permutations pair_query0848.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1649 pair0848
        1649 848 8 1 16 13 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1649 pair_query0848
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 14 15 33
        96 2 12 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2158 ordered_query1038
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 15 14 33
        104 3 9 3 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2159 ordered_query0971
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 14 15 32
        104 3 10 4 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2225 ordered_query1037
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 15 14 32
        96 2 13 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2226 ordered_query0970
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0367 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1649_0953 :
    rowColumnCheck integerGrams directData pair1649 953 = true := by
  apply row_decoded_column integerGrams directData pair1649 pair0953
    953 pair_query0953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1649 pair0953
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1649 pair0953
      32 33 16 17 0
      0 0 0 0
      pair_query1649.permutations pair_query0953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1649 pair0953
        1649 953 8 1 16 4 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1649 pair_query0953
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0324 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 16 17 33
        170 2 25 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2160 ordered_query1172
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0722 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 17 16 33
        162 2 26 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2161 ordered_query1105
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 16 17 32
        162 2 25 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2227 ordered_query1171
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 17 16 32
        170 2 27 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2228 ordered_query1104
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0776 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1649_1054 :
    rowColumnCheck integerGrams directData pair1649 1054 = true := by
  apply row_decoded_column integerGrams directData pair1649 pair1054
    1054 pair_query1054.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1649 pair1054
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1649 pair1054
      32 33 18 19 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1649.permutations pair_query1054.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1649 pair1054
        1649 1054 8 1 16 14 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1649 pair_query1054
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0334 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 18 19 33
        34 1 32 23 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query2162 ordered_query1306
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 19 18 33
        42 2 26 22 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query2163 ordered_query1239
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 18 19 32
        42 2 27 23 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query2229 ordered_query1305
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 19 18 32
        34 1 33 22 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query2230 ordered_query1238
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1342 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1649_1289 :
    rowColumnCheck integerGrams directData pair1649 1289 = true := by
  apply row_decoded_column integerGrams directData pair1649 pair1289
    1289 pair_query1289.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1649 pair1289
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1649 pair1289
      32 33 23 24 0
      0 0 0 0
      pair_query1649.permutations pair_query1289.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1649 pair1289
        1649 1289 8 1 16 5 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1649 pair_query1289
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0325 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 23 24 33
        138 2 25 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2167 ordered_query1641
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0722 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 24 23 33
        130 2 26 20 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2168 ordered_query1574
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 23 24 32
        130 2 25 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2234 ordered_query1640
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 24 23 32
        138 2 27 20 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2235 ordered_query1573
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0776 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1649_1376 :
    rowColumnCheck integerGrams directData pair1649 1376 = true := by
  apply row_decoded_column integerGrams directData pair1649 pair1376
    1376 pair_query1376.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1649 pair1376
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1649 pair1376
      32 33 25 26 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1649.permutations pair_query1376.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1649 pair1376
        1649 1376 8 1 16 15 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1649 pair_query1376
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0335 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 25 26 33
        2 1 32 23 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query2169 ordered_query1775
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 26 25 33
        10 2 26 22 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query2170 ordered_query1708
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 25 26 32
        10 2 27 23 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query2236 ordered_query1774
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 26 25 32
        2 1 33 22 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query2237 ordered_query1707
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1342 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1649_1576 :
    rowColumnCheck integerGrams directData pair1649 1576 = true := by
  apply row_decoded_column integerGrams directData pair1649 pair1576
    1576 pair_query1576.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1649 pair1576
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1649 pair1576
      32 33 30 31 0
      0 0 0 0
      pair_query1649.permutations pair_query1576.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1649 pair1576
        1649 1576 8 1 16 6 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1649 pair_query1576
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0326 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 30 31 33
        136 1 16 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2174 ordered_query2110
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0666 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 31 30 33
        128 1 26 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2175 ordered_query2043
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 30 31 32
        128 1 16 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2241 ordered_query2109
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 31 30 32
        136 1 36 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2242 ordered_query2042
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1446 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1649_1649 :
    rowColumnCheck integerGrams directData pair1649 1649 = true := by
  apply row_decoded_column integerGrams directData pair1649 pair1649
    1649 pair_query1649.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1649 pair1649
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1649 pair1649
      32 33 32 33 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query1649.permutations pair_query1649.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1649 pair1649
        1649 1649 8 1 16 16 20
        1 1 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query1649 pair_query1649
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0336 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 32 33 33
        0 0 32 33 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query2176 ordered_query2244
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 33 32 33
        8 1 26 26 40
        1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query2177 ordered_query2177
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 32 33 32
        8 1 36 36 40
        1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query2243 ordered_query2243
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1476 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 33 32 32
        0 0 33 32 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query2244 ordered_query2176
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2243 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_1649_1814 :
    rowColumnCheck integerGrams directData pair1649 1814 = true := by
  apply row_decoded_column integerGrams directData pair1649 pair1814
    1814 pair_query1814.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1649 pair1814
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1649 pair1814
      32 33 37 38 0
      0 0 0 0
      pair_query1649.permutations pair_query1814.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1649 pair1814
        1649 1814 8 1 16 7 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1649 pair_query1814
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 37 38 33
        169 3 2 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2181 ordered_query2579
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 38 37 33
        161 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2182 ordered_query2512
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 37 38 32
        161 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2248 ordered_query2578
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 38 37 32
        169 3 4 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2249 ordered_query2511
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1649_1873 :
    rowColumnCheck integerGrams directData pair1649 1873 = true := by
  apply row_decoded_column integerGrams directData pair1649 pair1873
    1873 pair_query1873.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1649 pair1873
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1649 pair1873
      32 33 39 40 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1649.permutations pair_query1873.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1649 pair1873
        1649 1873 8 1 16 17 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1649 pair_query1873
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0337 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 39 40 33
        33 2 3 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2183 ordered_query2713
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 40 39 33
        41 3 3 9 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2184 ordered_query2646
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 39 40 32
        41 3 4 10 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2250 ordered_query2712
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 40 39 32
        33 2 4 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2251 ordered_query2645
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0124 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1649_2069 :
    rowColumnCheck integerGrams directData pair1649 2069 = true := by
  apply row_decoded_column integerGrams directData pair1649 pair2069
    2069 pair_query2069.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1649 pair2069
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1649 pair2069
      32 33 47 48 0
      0 0 0 0
      pair_query1649.permutations pair_query2069.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1649 pair2069
        1649 2069 8 1 16 8 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1649 pair_query2069
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0328 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 47 48 33
        185 3 2 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2191 ordered_query3249
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 48 47 33
        177 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2192 ordered_query3182
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 47 48 32
        177 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2258 ordered_query3248
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 48 47 32
        185 3 4 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2259 ordered_query3181
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1649_2108 :
    rowColumnCheck integerGrams directData pair1649 2108 = true := by
  apply row_decoded_column integerGrams directData pair1649 pair2108
    2108 pair_query2108.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1649 pair2108
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1649 pair2108
      32 33 49 50 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1649.permutations pair_query2108.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1649 pair2108
        1649 2108 8 1 16 18 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1649 pair_query2108
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0338 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 49 50 33
        49 2 3 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2193 ordered_query3383
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 50 49 33
        57 3 3 9 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2194 ordered_query3316
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 49 50 32
        57 3 4 10 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2260 ordered_query3382
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 50 49 32
        49 2 4 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2261 ordered_query3315
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0124 (by decide +kernel))
  · exact scalar065_12

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
