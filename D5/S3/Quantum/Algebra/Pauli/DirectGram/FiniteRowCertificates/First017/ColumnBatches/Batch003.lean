/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First017/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First017/ColumnBatches/Batch003.coefficient_1004_2226
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Entries017Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Entries058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1004_2226 :
    rowColumnCheck integerGrams directData pair1004 2226 = true := by
  apply row_decoded_column integerGrams directData pair1004 pair2226
    2226 pair_query2226.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1004 pair2226
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1004 pair2226
      17 18 57 60 0
      0 0 0 0
      pair_query1004.permutations pair_query2226.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1004 pair2226
        1004 2226 128 1 14 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1004 pair_query2226
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 57 60 18
        26 3 2 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1196 ordered_query4038
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 60 57 18
        154 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1199 ordered_query3837
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 57 60 17
        154 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1263 ordered_query4037
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 60 57 17
        26 3 3 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1266 ordered_query3836
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1004_2234 :
    rowColumnCheck integerGrams directData pair1004 2234 = true := by
  apply row_decoded_column integerGrams directData pair1004 pair2234
    2234 pair_query2234.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1004 pair2234
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1004 pair2234
      17 18 58 59 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1004.permutations pair_query2234.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1004 pair2234
        1004 2234 128 1 14 19 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1004 pair_query2234
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 58 59 18
        18 2 2 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1197 ordered_query3971
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 59 58 18
        146 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1198 ordered_query3904
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 58 59 17
        146 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1264 ordered_query3970
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 59 58 17
        18 2 3 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1265 ordered_query3903
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0095 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1005_0002 :
    rowColumnCheck integerGrams directData pair1005 2 = true := by
  apply row_decoded_column integerGrams directData pair1005 pair0002
    2 pair_query0002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1005 pair0002
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1005 pair0002
      17 19 0 2 0
      0 0 0 0
      pair_query1005.permutations pair_query0002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1005 pair0002
        1005 2 136 1 14 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1005 pair_query0002
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 0 2 19
        10 2 17 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1139 ordered_query0153
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 2 0 19
        130 2 19 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1141 ordered_query0019
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0532 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 0 2 17
        130 2 17 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1273 ordered_query0151
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 2 0 17
        10 2 19 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1275 ordered_query0017
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0532 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1005_0069 :
    rowColumnCheck integerGrams directData pair1005 69 = true := by
  apply row_decoded_column integerGrams directData pair1005 pair0069
    69 pair_query0069.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1005 pair0069
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1005 pair0069
      17 19 1 3 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1005.permutations pair_query0069.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1005 pair0069
        1005 69 136 1 14 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1005 pair_query0069
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 1 3 19
        2 1 11 3 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1140 ordered_query0220
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0443 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 3 1 19
        138 2 18 8 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1142 ordered_query0086
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 1 3 17
        138 2 19 9 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1274 ordered_query0218
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 3 1 17
        2 1 13 1 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1276 ordered_query0084
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0521 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_1005_0264 :
    rowColumnCheck integerGrams directData pair1005 264 = true := by
  apply row_decoded_column integerGrams directData pair1005 pair0264
    264 pair_query0264.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1005 pair0264
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1005 pair0264
      17 19 4 6 0
      0 0 0 0
      pair_query1005.permutations pair_query0264.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1005 pair0264
        1005 264 136 1 14 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1005 pair_query0264
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 4 6 19
        14 3 8 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1143 ordered_query0421
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 6 4 19
        134 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1145 ordered_query0287
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 4 6 17
        134 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1277 ordered_query0419
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 6 4 17
        14 3 10 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1279 ordered_query0285
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1005_0327 :
    rowColumnCheck integerGrams directData pair1005 327 = true := by
  apply row_decoded_column integerGrams directData pair1005 pair0327
    327 pair_query0327.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1005 pair0327
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1005 pair0327
      17 19 5 7 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1005.permutations pair_query0327.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1005 pair0327
        1005 327 136 1 14 11 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1005 pair_query0327
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 5 7 19
        6 2 11 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1144 ordered_query0488
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 7 5 19
        142 3 9 3 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1146 ordered_query0354
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 5 7 17
        142 3 10 4 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1278 ordered_query0486
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 7 5 17
        6 2 13 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1280 ordered_query0352
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0366 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1005_0510 :
    rowColumnCheck integerGrams directData pair1005 510 = true := by
  apply row_decoded_column integerGrams directData pair1005 pair0510
    510 pair_query0510.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1005 pair0510
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1005 pair0510
      17 19 8 10 0
      0 0 0 0
      pair_query1005.permutations pair_query0510.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1005 pair0510
        1005 510 136 1 14 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1005 pair_query0510
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 8 10 19
        78 3 8 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1147 ordered_query0689
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 10 8 19
        198 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1149 ordered_query0555
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 8 10 17
        198 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1281 ordered_query0687
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 10 8 17
        78 3 10 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1283 ordered_query0553
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1005_0569 :
    rowColumnCheck integerGrams directData pair1005 569 = true := by
  apply row_decoded_column integerGrams directData pair1005 pair0569
    569 pair_query0569.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1005 pair0569
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1005 pair0569
      17 19 9 11 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1005.permutations pair_query0569.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1005 pair0569
        1005 569 136 1 14 12 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1005 pair_query0569
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 9 11 19
        70 2 11 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1148 ordered_query0756
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 11 9 19
        206 3 9 3 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1150 ordered_query0622
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 9 11 17
        206 3 10 4 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1282 ordered_query0754
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 11 9 17
        70 2 13 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1284 ordered_query0620
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0366 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1005_0740 :
    rowColumnCheck integerGrams directData pair1005 740 = true := by
  apply row_decoded_column integerGrams directData pair1005 pair0740
    740 pair_query0740.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1005 pair0740
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1005 pair0740
      17 19 12 14 0
      0 0 0 0
      pair_query1005.permutations pair_query0740.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1005 pair0740
        1005 740 136 1 14 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1005 pair_query0740
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 12 14 19
        74 3 8 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1151 ordered_query0957
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 14 12 19
        194 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1153 ordered_query0823
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 12 14 17
        194 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1285 ordered_query0955
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 14 12 17
        74 3 10 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1287 ordered_query0821
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1005_0795 :
    rowColumnCheck integerGrams directData pair1005 795 = true := by
  apply row_decoded_column integerGrams directData pair1005 pair0795
    795 pair_query0795.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1005 pair0795
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1005 pair0795
      17 19 13 15 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1005.permutations pair_query0795.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1005 pair0795
        1005 795 136 1 14 13 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1005 pair_query0795
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 13 15 19
        66 2 11 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1152 ordered_query1024
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 15 13 19
        202 3 9 3 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1154 ordered_query0890
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 13 15 17
        202 3 10 4 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1286 ordered_query1022
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 15 13 17
        66 2 13 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1288 ordered_query0888
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0366 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1005_0954 :
    rowColumnCheck integerGrams directData pair1005 954 = true := by
  apply row_decoded_column integerGrams directData pair1005 pair0954
    954 pair_query0954.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1005 pair0954
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1005 pair0954
      17 19 16 18 0
      0 0 0 0
      pair_query1005.permutations pair_query0954.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1005 pair0954
        1005 954 136 1 14 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1005 pair_query0954
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 16 18 19
        8 1 14 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1155 ordered_query1225
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 18 16 19
        128 1 34 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1157 ordered_query1091
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1364 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 16 18 17
        128 1 14 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1289 ordered_query1223
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 18 16 17
        8 1 34 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1291 ordered_query1089
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1364 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1005_1005 :
    rowColumnCheck integerGrams directData pair1005 1005 = true := by
  apply row_decoded_column integerGrams directData pair1005 pair1005
    1005 pair_query1005.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1005 pair1005
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1005 pair1005
      17 19 17 19 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query1005.permutations pair_query1005.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1005 pair1005
        1005 1005 136 1 14 14 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query1005 pair_query1005
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 17 19 19
        0 0 17 19 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query1156 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 19 17 19
        136 1 24 24 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query1158 ordered_query1158
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0984 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 17 19 17
        136 1 34 34 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query1290 ordered_query1290
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1394 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 17 17
        0 0 19 17 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query1292 ordered_query1156
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1290 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_1005_1290 :
    rowColumnCheck integerGrams directData pair1005 1290 = true := by
  apply row_decoded_column integerGrams directData pair1005 pair1290
    1290 pair_query1290.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1005 pair1290
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1005 pair1290
      17 19 23 25 0
      0 0 0 0
      pair_query1005.permutations pair_query1290.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1005 pair1290
        1005 1290 136 1 14 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1005 pair_query1290
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 23 25 19
        40 2 25 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1162 ordered_query1694
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0722 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 25 23 19
        160 2 27 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1164 ordered_query1560
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0776 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 23 25 17
        160 2 25 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1296 ordered_query1692
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0722 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 25 23 17
        40 2 27 20 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1298 ordered_query1558
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0776 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1005_1334 :
    rowColumnCheck integerGrams directData pair1005 1334 = true := by
  apply row_decoded_column integerGrams directData pair1005 pair1334
    1334 pair_query1334.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1005 pair1334
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1005 pair1334
      17 19 24 26 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1005.permutations pair_query1334.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1005 pair1334
        1005 1334 136 1 14 15 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1005 pair_query1334
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 24 26 19
        32 1 31 23 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1163 ordered_query1761
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 26 24 19
        168 2 26 22 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1165 ordered_query1627
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 24 26 17
        168 2 27 23 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1297 ordered_query1759
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 26 24 17
        32 1 33 21 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1299 ordered_query1625
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1341 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1005_1577 :
    rowColumnCheck integerGrams directData pair1005 1577 = true := by
  apply row_decoded_column integerGrams directData pair1005 pair1577
    1577 pair_query1577.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1005 pair1577
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1005 pair1577
      17 19 30 32 0
      0 0 0 0
      pair_query1005.permutations pair_query1577.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1005 pair1577
        1005 1577 136 1 14 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1005 pair_query1577
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 30 32 19
        42 2 21 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1169 ordered_query2163
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 32 30 19
        162 2 23 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1171 ordered_query2029
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0668 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 30 32 17
        162 2 21 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1303 ordered_query2161
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 32 30 17
        42 2 23 24 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1305 ordered_query2027
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0668 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1005_1614 :
    rowColumnCheck integerGrams directData pair1005 1614 = true := by
  apply row_decoded_column integerGrams directData pair1005 pair1614
    1614 pair_query1614.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1005 pair1614
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1005 pair1614
      17 19 31 33 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1005.permutations pair_query1614.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1005 pair1614
        1005 1614 136 1 14 16 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1005 pair_query1614
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 31 33 19
        34 1 21 33 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1170 ordered_query2230
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0873 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 33 31 19
        170 2 22 26 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1172 ordered_query2096
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 31 33 17
        170 2 23 27 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1304 ordered_query2228
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 33 31 17
        34 1 23 31 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1306 ordered_query2094
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0951 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1005_1815 :
    rowColumnCheck integerGrams directData pair1005 1815 = true := by
  apply row_decoded_column integerGrams directData pair1005 pair1815
    1815 pair_query1815.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1005 pair1815
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1005 pair1815
      17 19 37 39 0
      0 0 0 0
      pair_query1005.permutations pair_query1815.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1005 pair1815
        1005 1815 136 1 14 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1005 pair_query1815
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 37 39 19
        11 3 2 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1176 ordered_query2632
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 39 37 19
        131 3 4 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1178 ordered_query2498
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 37 39 17
        131 3 2 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1310 ordered_query2630
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 39 37 17
        11 3 4 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1312 ordered_query2496
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1005_1845 :
    rowColumnCheck integerGrams directData pair1005 1845 = true := by
  apply row_decoded_column integerGrams directData pair1005 pair1845
    1845 pair_query1845.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1005 pair1845
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1005 pair1845
      17 19 38 40 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1005.permutations pair_query1845.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1005 pair1845
        1005 1845 136 1 14 17 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1005 pair_query1845
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0297 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 38 40 19
        3 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1177 ordered_query2699
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 40 38 19
        139 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1179 ordered_query2565
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 38 40 17
        139 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1311 ordered_query2697
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 40 38 17
        3 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1313 ordered_query2563
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1005_2070 :
    rowColumnCheck integerGrams directData pair1005 2070 = true := by
  apply row_decoded_column integerGrams directData pair1005 pair2070
    2070 pair_query2070.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1005 pair2070
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1005 pair2070
      17 19 47 49 0
      0 0 0 0
      pair_query1005.permutations pair_query2070.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1005 pair2070
        1005 2070 136 1 14 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1005 pair_query2070
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 47 49 19
        27 3 2 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1186 ordered_query3302
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 49 47 19
        147 3 4 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1188 ordered_query3168
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 47 49 17
        147 3 2 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1320 ordered_query3300
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 49 47 17
        27 3 4 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1322 ordered_query3166
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1005_2090 :
    rowColumnCheck integerGrams directData pair1005 2090 = true := by
  apply row_decoded_column integerGrams directData pair1005 pair2090
    2090 pair_query2090.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1005 pair2090
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1005 pair2090
      17 19 48 50 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1005.permutations pair_query2090.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1005 pair2090
        1005 2090 136 1 14 18 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1005 pair_query2090
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 48 50 19
        19 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1187 ordered_query3369
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 50 48 19
        155 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1189 ordered_query3235
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 48 50 17
        155 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1321 ordered_query3367
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 50 48 17
        19 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1323 ordered_query3233
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
