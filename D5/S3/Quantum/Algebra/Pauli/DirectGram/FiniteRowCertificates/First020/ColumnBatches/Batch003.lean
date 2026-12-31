/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First020/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First020/ColumnBatches/Batch003.coefficient_1151_2229
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Entries020Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1151_2229 :
    rowColumnCheck integerGrams directData pair1151 2229 = true := by
  apply row_decoded_column integerGrams directData pair1151 pair2229
    2229 pair_query2229.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1151 pair2229
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1151 pair2229
      20 21 57 63 0
      0 0 0 0
      pair_query1151.permutations pair_query2229.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1151 pair2229
        1151 2229 64 1 14 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1151 pair_query2229
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 57 63 21
        22 3 2 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1397 ordered_query4242
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 63 57 21
        86 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1403 ordered_query3840
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 57 63 20
        86 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1464 ordered_query4241
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 63 57 20
        22 3 3 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1470 ordered_query3839
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1151_2258 :
    rowColumnCheck integerGrams directData pair1151 2258 = true := by
  apply row_decoded_column integerGrams directData pair1151 pair2258
    2258 pair_query2258.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1151 pair2258
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1151 pair2258
      20 21 61 62 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1151.permutations pair_query2258.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1151 pair2258
        1151 2258 64 1 14 19 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1151 pair_query2258
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 61 62 21
        18 2 5 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1401 ordered_query4175
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 62 61 21
        82 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1402 ordered_query4108
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 61 62 20
        82 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1468 ordered_query4174
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 62 61 20
        18 2 6 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1469 ordered_query4107
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0182 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1152_0008 :
    rowColumnCheck integerGrams directData pair1152 8 = true := by
  apply row_decoded_column integerGrams directData pair1152 pair0008
    8 pair_query0008.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair0008
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1152 pair0008
      20 22 0 8 0
      0 0 0 0
      pair_query1152.permutations pair_query0008.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1152 pair0008
        1152 8 68 1 14 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1152 pair_query0008
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 0 8 22
        6 2 17 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1340 ordered_query0558
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 8 0 22
        66 2 19 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1348 ordered_query0022
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0532 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 0 8 20
        66 2 17 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1474 ordered_query0556
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 8 0 20
        6 2 19 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1482 ordered_query0020
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0532 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1152_0075 :
    rowColumnCheck integerGrams directData pair1152 75 = true := by
  apply row_decoded_column integerGrams directData pair1152 pair0075
    75 pair_query0075.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair0075
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1152 pair0075
      20 22 1 9 0
      0 0 0 0
      pair_query1152.permutations pair_query0075.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1152 pair0075
        1152 75 68 1 14 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1152 pair_query0075
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 1 9 22
        14 3 11 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1341 ordered_query0625
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 9 1 22
        74 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1349 ordered_query0089
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 1 9 20
        74 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1475 ordered_query0623
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 9 1 20
        14 3 13 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1483 ordered_query0087
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1152_0141 :
    rowColumnCheck integerGrams directData pair1152 141 = true := by
  apply row_decoded_column integerGrams directData pair1152 pair0141
    141 pair_query0141.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair0141
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1152 pair0141
      20 22 2 10 0
      0 0 0 0
      pair_query1152.permutations pair_query0141.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1152 pair0141
        1152 141 68 1 14 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1152 pair_query0141
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 2 10 22
        142 3 11 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1342 ordered_query0692
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 10 2 22
        202 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1350 ordered_query0156
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 2 10 20
        202 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1476 ordered_query0690
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 10 2 20
        142 3 13 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1484 ordered_query0154
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1152_0206 :
    rowColumnCheck integerGrams directData pair1152 206 = true := by
  apply row_decoded_column integerGrams directData pair1152 pair0206
    206 pair_query0206.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair0206
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1152 pair0206
      20 22 3 11 0
      0 0 0 0
      pair_query1152.permutations pair_query0206.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1152 pair0206
        1152 206 68 1 14 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1152 pair_query0206
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 3 11 22
        134 3 11 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1343 ordered_query0759
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 11 3 22
        194 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1351 ordered_query0223
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 3 11 20
        194 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1477 ordered_query0757
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 11 3 20
        134 3 13 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1485 ordered_query0221
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1152_0270 :
    rowColumnCheck integerGrams directData pair1152 270 = true := by
  apply row_decoded_column integerGrams directData pair1152 pair0270
    270 pair_query0270.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair0270
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1152 pair0270
      20 22 4 12 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1152.permutations pair_query0270.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1152 pair0270
        1152 270 68 1 14 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1152 pair_query0270
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 4 12 22
        2 1 14 6 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1344 ordered_query0826
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 12 4 22
        70 2 18 8 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1352 ordered_query0290
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 4 12 20
        70 2 19 9 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1478 ordered_query0824
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 12 4 20
        2 1 16 4 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1486 ordered_query0288
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0644 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_1152_0333 :
    rowColumnCheck integerGrams directData pair1152 333 = true := by
  apply row_decoded_column integerGrams directData pair1152 pair0333
    333 pair_query0333.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair0333
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1152 pair0333
      20 22 5 13 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1152.permutations pair_query0333.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1152 pair0333
        1152 333 68 1 14 11 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1152 pair_query0333
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 5 13 22
        10 2 11 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1345 ordered_query0893
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 13 5 22
        78 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1353 ordered_query0357
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 5 13 20
        78 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1479 ordered_query0891
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 13 5 20
        10 2 13 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1487 ordered_query0355
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0366 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1152_0395 :
    rowColumnCheck integerGrams directData pair1152 395 = true := by
  apply row_decoded_column integerGrams directData pair1152 pair0395
    395 pair_query0395.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair0395
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1152 pair0395
      20 22 6 14 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1152.permutations pair_query0395.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1152 pair0395
        1152 395 68 1 14 12 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1152 pair_query0395
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 6 14 22
        138 2 11 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1346 ordered_query0960
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 14 6 22
        206 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1354 ordered_query0424
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 6 14 20
        206 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1480 ordered_query0958
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 14 6 20
        138 2 13 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1488 ordered_query0422
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0366 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1152_0456 :
    rowColumnCheck integerGrams directData pair1152 456 = true := by
  apply row_decoded_column integerGrams directData pair1152 pair0456
    456 pair_query0456.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair0456
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1152 pair0456
      20 22 7 15 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1152.permutations pair_query0456.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1152 pair0456
        1152 456 68 1 14 13 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1152 pair_query0456
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 7 15 22
        130 2 11 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1347 ordered_query1027
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 15 7 22
        198 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1355 ordered_query0491
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 7 15 20
        198 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1481 ordered_query1025
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 15 7 20
        130 2 13 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1489 ordered_query0489
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0366 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1152_0957 :
    rowColumnCheck integerGrams directData pair1152 957 = true := by
  apply row_decoded_column integerGrams directData pair1152 pair0957
    957 pair_query0957.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair0957
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1152 pair0957
      20 22 16 21 0
      0 0 0 0
      pair_query1152.permutations pair_query0957.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1152 pair0957
        1152 957 68 1 14 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1152 pair_query0957
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 16 21 22
        4 1 14 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1356 ordered_query1429
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 21 16 22
        64 1 34 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1361 ordered_query1094
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1364 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 16 21 20
        64 1 14 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1490 ordered_query1427
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 21 16 20
        4 1 34 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1495 ordered_query1092
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1364 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1152_1152 :
    rowColumnCheck integerGrams directData pair1152 1152 = true := by
  apply row_decoded_column integerGrams directData pair1152 pair1152
    1152 pair_query1152.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair1152
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1152 pair1152
      20 22 20 22 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query1152.permutations pair_query1152.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1152 pair1152
        1152 1152 68 1 14 14 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query1152 pair_query1152
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 22 22
        0 0 20 22 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query1496
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1362 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 22 20 22
        68 1 24 24 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query1362 ordered_query1362
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0984 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 20 22 20
        68 1 34 34 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query1494 ordered_query1494
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1394 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 22 20 20
        0 0 22 20 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query1496 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1494 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_1152_1293 :
    rowColumnCheck integerGrams directData pair1152 1293 = true := by
  apply row_decoded_column integerGrams directData pair1152 pair1293
    1293 pair_query1293.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair1293
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1152 pair1293
      20 22 23 28 0
      0 0 0 0
      pair_query1152.permutations pair_query1293.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1152 pair1293
        1152 1293 68 1 14 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1152 pair_query1293
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 23 28 22
        36 2 25 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1363 ordered_query1898
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0722 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 28 23 22
        96 2 27 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1368 ordered_query1563
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0776 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 23 28 20
        96 2 25 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1497 ordered_query1896
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0722 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 28 23 20
        36 2 27 20 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1502 ordered_query1561
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0776 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1152_1460 :
    rowColumnCheck integerGrams directData pair1152 1460 = true := by
  apply row_decoded_column integerGrams directData pair1152 pair1460
    1460 pair_query1460.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair1460
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1152 pair1460
      20 22 27 29 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1152.permutations pair_query1460.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1152 pair1460
        1152 1460 68 1 14 15 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1152 pair_query1460
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 27 29 22
        32 1 34 26 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1367 ordered_query1965
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1386 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 29 27 22
        100 2 26 22 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1369 ordered_query1831
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 27 29 20
        100 2 27 23 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1501 ordered_query1963
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 29 27 20
        32 1 36 24 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1503 ordered_query1829
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1464 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1152_1580 :
    rowColumnCheck integerGrams directData pair1152 1580 = true := by
  apply row_decoded_column integerGrams directData pair1152 pair1580
    1580 pair_query1580.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair1580
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1152 pair1580
      20 22 30 35 0
      0 0 0 0
      pair_query1152.permutations pair_query1580.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1152 pair1580
        1152 1580 68 1 14 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1152 pair_query1580
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 30 35 22
        38 2 21 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1370 ordered_query2367
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 35 30 22
        98 2 23 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1375 ordered_query2032
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0668 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 30 35 20
        98 2 21 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1504 ordered_query2365
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 35 30 20
        38 2 23 24 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1509 ordered_query2030
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0668 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1152_1719 :
    rowColumnCheck integerGrams directData pair1152 1719 = true := by
  apply row_decoded_column integerGrams directData pair1152 pair1719
    1719 pair_query1719.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair1719
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1152 pair1719
      20 22 34 36 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1152.permutations pair_query1719.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1152 pair1719
        1152 1719 68 1 14 16 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1152 pair_query1719
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 34 36 22
        34 1 24 36 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1374 ordered_query2434
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0996 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 36 34 22
        102 2 22 26 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1376 ordered_query2300
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 34 36 20
        102 2 23 27 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1508 ordered_query2432
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 36 34 20
        34 1 26 34 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1510 ordered_query2298
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1074 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1152_1818 :
    rowColumnCheck integerGrams directData pair1152 1818 = true := by
  apply row_decoded_column integerGrams directData pair1152 pair1818
    1818 pair_query1818.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair1818
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1152 pair1818
      20 22 37 42 0
      0 0 0 0
      pair_query1152.permutations pair_query1818.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1152 pair1818
        1152 1818 68 1 14 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1152 pair_query1818
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 37 42 22
        7 3 2 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1377 ordered_query2836
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 42 37 22
        67 3 4 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1382 ordered_query2501
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 37 42 20
        67 3 2 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1511 ordered_query2834
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 42 37 20
        7 3 4 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1516 ordered_query2499
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1152_1929 :
    rowColumnCheck integerGrams directData pair1152 1929 = true := by
  apply row_decoded_column integerGrams directData pair1152 pair1929
    1929 pair_query1929.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair1929
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1152 pair1929
      20 22 41 43 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1152.permutations pair_query1929.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1152 pair1929
        1152 1929 68 1 14 17 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1152 pair_query1929
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0297 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 41 43 22
        3 2 5 16 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1381 ordered_query2903
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 43 41 22
        71 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1383 ordered_query2769
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 41 43 20
        71 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1515 ordered_query2901
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 43 41 20
        3 2 7 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1517 ordered_query2767
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0210 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1152_2073 :
    rowColumnCheck integerGrams directData pair1152 2073 = true := by
  apply row_decoded_column integerGrams directData pair1152 pair2073
    2073 pair_query2073.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair2073
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1152 pair2073
      20 22 47 52 0
      0 0 0 0
      pair_query1152.permutations pair_query2073.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1152 pair2073
        1152 2073 68 1 14 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1152 pair_query2073
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 47 52 22
        23 3 2 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1387 ordered_query3506
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 52 47 22
        83 3 4 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1392 ordered_query3171
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 47 52 20
        83 3 2 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1521 ordered_query3504
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 52 47 20
        23 3 4 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1526 ordered_query3169
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1152_2144 :
    rowColumnCheck integerGrams directData pair1152 2144 = true := by
  apply row_decoded_column integerGrams directData pair1152 pair2144
    2144 pair_query2144.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair2144
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1152 pair2144
      20 22 51 53 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1152.permutations pair_query2144.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1152 pair2144
        1152 2144 68 1 14 18 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1152 pair_query2144
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 51 53 22
        19 2 5 16 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1391 ordered_query3573
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 53 51 22
        87 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1393 ordered_query3439
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 51 53 20
        87 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1525 ordered_query3571
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 53 51 20
        19 2 7 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1527 ordered_query3437
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0210 (by decide +kernel))
  · exact scalar065_12

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
