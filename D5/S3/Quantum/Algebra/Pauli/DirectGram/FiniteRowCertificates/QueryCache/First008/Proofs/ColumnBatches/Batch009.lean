/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch009
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch009.coefficient_0516_2265
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.MapsAndSupport028
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Pairs028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Pairs028Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0516_2265 :
    rowColumnCheck integerGrams directData pair0516 2265 = true := by
  apply row_decoded_column integerGrams directData pair0516 pair2265
    2265 pair_query2265.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair2265
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0516 pair2265
      8 16 62 64 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0516.permutations pair_query2265.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0516 pair2265
        516 2265 70 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0516 pair_query2265
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 62 64 16
        16 1 5 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0598 ordered_query4304
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 64 62 16
        86 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0600 ordered_query4170
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 62 64 8
        86 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1134 ordered_query4296
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 64 62 8
        16 1 7 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1136 ordered_query4162
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0295 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0517_0087 :
    rowColumnCheck integerGrams directData pair0517 87 = true := by
  apply row_decoded_column integerGrams directData pair0517 pair0087
    87 pair_query0087.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0517 pair0087
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0517 pair0087
      8 17 1 21 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0517.permutations pair_query0087.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0517 pair0087
        517 87 78 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0517 pair_query0087
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 1 21 17
        76 2 10 11 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0537 ordered_query1424
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 1 17
        2 1 5 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0557 ordered_query0084
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 1 21 8
        2 1 11 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1140 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0455 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 21 1 8
        76 2 2 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1160 ordered_query0075
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0057 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0517_0342 :
    rowColumnCheck integerGrams directData pair0517 342 = true := by
  apply row_decoded_column integerGrams directData pair0517 pair0342
    342 pair_query0342.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0517 pair0342
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0517 pair0342
      8 17 5 22 0
      0 0 0 0
      pair_query0517.permutations pair_query0342.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0517 pair0342
        517 342 78 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0517 pair_query0342
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 5 22 17
        72 2 20 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0541 ordered_query1491
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 22 5 17
        6 2 8 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0558 ordered_query0352
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 5 22 8
        6 2 11 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1144 ordered_query1482
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 22 5 8
        72 2 2 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1161 ordered_query0343
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0517_0517 :
    rowColumnCheck integerGrams directData pair0517 517 = true := by
  apply row_decoded_column integerGrams directData pair0517 pair0517
    517 pair_query0517.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0517 pair0517
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0517 pair0517
      8 17 8 17 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0517.permutations pair_query0517.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0517 pair0517
        517 517 78 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0517 pair_query0517
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 17 17
        0 0 8 17 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query1156
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 17 8 17
        78 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0553 ordered_query0553
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 8 17 8
        78 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1147 ordered_query1147
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 17 8 8
        0 0 17 8 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1156 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1147 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0517_0574 :
    rowColumnCheck integerGrams directData pair0517 574 = true := by
  apply row_decoded_column integerGrams directData pair0517 pair0574
    574 pair_query0574.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0517 pair0574
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0517 pair0574
      8 17 9 16 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0517.permutations pair_query0574.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0517 pair0574
        517 574 78 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0517 pair_query0574
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 16 17
        8 1 2 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query1089
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 16 9 17
        70 2 1 2 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0552 ordered_query0620
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 9 16 8
        70 2 11 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1148 ordered_query1080
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 16 9 8
        8 1 14 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1155 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0572 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0517_0634 :
    rowColumnCheck integerGrams directData pair0517 634 = true := by
  apply row_decoded_column integerGrams directData pair0517 pair0634
    634 pair_query0634.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0517 pair0634
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0517 pair0634
      8 17 10 19 0
      0 0 0 0
      pair_query0517.permutations pair_query0634.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0517 pair0634
        517 634 78 3 1 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0517 pair_query0634
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 19 17
        136 1 2 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query1290
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 19 10 17
        198 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0555 ordered_query0687
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 10 19 8
        198 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1149 ordered_query1281
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 19 10 8
        136 1 24 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1158 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0972 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0517_0689 :
    rowColumnCheck integerGrams directData pair0517 689 = true := by
  apply row_decoded_column integerGrams directData pair0517 pair0689
    689 pair_query0689.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0517 pair0689
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0517 pair0689
      8 17 11 18 0
      0 0 0 0
      pair_query0517.permutations pair_query0689.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0517 pair0689
        517 689 78 3 1 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0517 pair_query0689
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 18 17
        128 1 2 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query1223
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 18 11 17
        206 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0554 ordered_query0754
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 11 18 8
        206 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1150 ordered_query1214
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 18 11 8
        128 1 34 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1157 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1372 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0517_0800 :
    rowColumnCheck integerGrams directData pair0517 800 = true := by
  apply row_decoded_column integerGrams directData pair0517 pair0800
    800 pair_query0800.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0517 pair0800
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0517 pair0800
      8 17 13 20 0
      0 0 0 0
      pair_query0517.permutations pair_query0800.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0517 pair0800
        517 800 78 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0517 pair_query0800
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 13 20 17
        12 2 20 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0549 ordered_query1357
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 20 13 17
        66 2 8 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0556 ordered_query0888
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 13 20 8
        66 2 11 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1152 ordered_query1348
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 20 13 8
        12 2 2 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1159 ordered_query0879
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0517_1343 :
    rowColumnCheck integerGrams directData pair0517 1343 = true := by
  apply row_decoded_column integerGrams directData pair0517 pair1343
    1343 pair_query1343.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0517 pair1343
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0517 pair1343
      8 17 24 35 0
      0 0 0 0
      pair_query0517.permutations pair_query1343.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0517 pair1343
        517 1343 78 3 1 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0517 pair_query1343
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 24 35 17
        110 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0560 ordered_query2362
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 24 17
        32 1 5 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query1625
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 24 35 8
        32 1 31 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1163 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 35 24 8
        110 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1174 ordered_query1616
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0517_1501 :
    rowColumnCheck integerGrams directData pair0517 1501 = true := by
  apply row_decoded_column integerGrams directData pair0517 pair1501
    1501 pair_query1501.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0517 pair1501
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0517 pair1501
      8 17 28 31 0
      0 0 0 0
      pair_query0517.permutations pair_query1501.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0517 pair1501
        517 1501 78 3 1 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0517 pair_query1501
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 31 17
        34 1 5 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query2094
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 31 28 17
        108 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0567 ordered_query1893
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 28 31 8
        108 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1167 ordered_query2085
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 31 28 8
        34 1 21 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1170 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0855 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0518_0152 :
    rowColumnCheck integerGrams directData pair0518 152 = true := by
  apply row_decoded_column integerGrams directData pair0518 pair0152
    152 pair_query0152.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0518 pair0152
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0518 pair0152
      8 18 2 21 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0518.permutations pair_query0152.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0518 pair0152
        518 152 206 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0518 pair_query0152
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 2 21 18
        204 2 10 11 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0538 ordered_query1425
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 2 18
        2 1 5 2 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0557 ordered_query0152
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 2 21 8
        2 1 12 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1208 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 21 2 8
        204 2 2 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1227 ordered_query0142
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0057 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0518_0403 :
    rowColumnCheck integerGrams directData pair0518 403 = true := by
  apply row_decoded_column integerGrams directData pair0518 pair0403
    403 pair_query0403.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0518 pair0403
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0518 pair0403
      8 18 6 22 0
      0 0 0 0
      pair_query0518.permutations pair_query0403.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0518 pair0403
        518 403 206 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0518 pair_query0403
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 6 22 18
        200 2 20 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0542 ordered_query1492
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 22 6 18
        6 2 8 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0558 ordered_query0420
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 6 22 8
        6 2 12 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1212 ordered_query1482
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 22 6 8
        200 2 2 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1228 ordered_query0410
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0518_0518 :
    rowColumnCheck integerGrams directData pair0518 518 = true := by
  apply row_decoded_column integerGrams directData pair0518 pair0518
    518 pair_query0518.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0518 pair0518
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0518 pair0518
      8 18 8 18 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0518.permutations pair_query0518.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0518 pair0518
        518 518 206 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0518 pair_query0518
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 18 18
        0 0 8 18 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query1224
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0554 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 18 8 18
        206 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0554 ordered_query0554
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 8 18 8
        206 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1214 ordered_query1214
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 18 8 8
        0 0 18 8 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1224 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1214 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0518_0577 :
    rowColumnCheck integerGrams directData pair0518 577 = true := by
  apply row_decoded_column integerGrams directData pair0518 pair0577
    577 pair_query0577.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0518 pair0577
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0518 pair0577
      8 18 9 19 0
      0 0 0 0
      pair_query0518.permutations pair_query0577.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0518 pair0577
        518 577 206 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0518 pair_query0577
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 19 18
        8 1 2 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query1291
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 19 9 18
        198 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0555 ordered_query0621
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 9 19 8
        198 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1215 ordered_query1281
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 19 9 8
        8 1 24 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1225 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0972 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0518_0631 :
    rowColumnCheck integerGrams directData pair0518 631 = true := by
  apply row_decoded_column integerGrams directData pair0518 pair0631
    631 pair_query0631.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0518 pair0631
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0518 pair0631
      8 18 10 16 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0518.permutations pair_query0631.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0518 pair0631
        518 631 206 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0518 pair_query0631
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 16 18
        136 1 2 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query1090
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 16 10 18
        70 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0552 ordered_query0688
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 10 16 8
        70 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1216 ordered_query1080
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 16 10 8
        136 1 14 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1222 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0572 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0518_0688 :
    rowColumnCheck integerGrams directData pair0518 688 = true := by
  apply row_decoded_column integerGrams directData pair0518 pair0688
    688 pair_query0688.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0518 pair0688
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0518 pair0688
      8 18 11 17 0
      0 0 0 0
      pair_query0518.permutations pair_query0688.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0518 pair0688
        518 688 206 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0518 pair_query0688
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 17 18
        128 1 2 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query1157
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 17 11 18
        78 3 1 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0553 ordered_query0755
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 11 17 8
        78 3 9 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1217 ordered_query1147
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 17 11 8
        128 1 24 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1223 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0972 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0518_0853 :
    rowColumnCheck integerGrams directData pair0518 853 = true := by
  apply row_decoded_column integerGrams directData pair0518 pair0853
    853 pair_query0853.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0518 pair0853
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0518 pair0853
      8 18 14 20 0
      0 0 0 0
      pair_query0518.permutations pair_query0853.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0518 pair0853
        518 853 206 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0518 pair_query0853
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 14 20 18
        140 2 20 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0550 ordered_query1358
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 20 14 18
        66 2 8 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0556 ordered_query0956
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 14 20 8
        66 2 12 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1220 ordered_query1348
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 20 14 8
        140 2 2 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1226 ordered_query0946
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0518_1385 :
    rowColumnCheck integerGrams directData pair0518 1385 = true := by
  apply row_decoded_column integerGrams directData pair0518 pair1385
    1385 pair_query1385.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0518 pair1385
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0518 pair1385
      8 18 25 35 0
      0 0 0 0
      pair_query0518.permutations pair_query1385.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0518 pair1385
        518 1385 206 3 1 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0518 pair_query1385
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 25 35 18
        238 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0561 ordered_query2363
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 25 18
        32 1 5 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query1693
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 25 35 8
        32 1 32 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1231 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 35 25 8
        238 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1241 ordered_query1683
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0518_1502 :
    rowColumnCheck integerGrams directData pair0518 1502 = true := by
  apply row_decoded_column integerGrams directData pair0518 pair1502
    1502 pair_query1502.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0518 pair1502
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0518 pair1502
      8 18 28 32 0
      0 0 0 0
      pair_query0518.permutations pair_query1502.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0518 pair1502
        518 1502 206 3 1 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0518 pair_query1502
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 32 18
        34 1 5 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query2162
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 32 28 18
        236 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0568 ordered_query1894
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 28 32 8
        236 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1234 ordered_query2152
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 32 28 8
        34 1 22 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1238 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0895 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
