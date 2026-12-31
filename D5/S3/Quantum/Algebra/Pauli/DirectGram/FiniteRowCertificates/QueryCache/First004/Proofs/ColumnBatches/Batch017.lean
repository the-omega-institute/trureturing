/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch017
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch017.coefficient_0281_2146
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.MapsAndSupport020
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0281_2146 :
    rowColumnCheck integerGrams directData pair0281 2146 = true := by
  apply row_decoded_column integerGrams directData pair0281 pair2146
    2146 pair_query2146.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0281 pair2146
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0281 pair2146
      4 23 51 55 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0281.permutations pair_query2146.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0281 pair2146
        281 2146 38 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0281 pair_query2146
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 55 23
        17 1 4 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 55 51 23
        55 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0323 ordered_query3440
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 51 55 4
        55 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1592 ordered_query3689
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 51 4
        17 1 8 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0334 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0281_2261 :
    rowColumnCheck integerGrams directData pair0281 2261 = true := by
  apply row_decoded_column integerGrams directData pair0281 pair2261
    2261 pair_query2261.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0281 pair2261
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0281 pair2261
      4 23 61 65 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0281.permutations pair_query2261.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0281 pair2261
        281 2261 38 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0281 pair_query2261
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 65 23
        16 1 4 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 65 61 23
        54 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0333 ordered_query4110
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 61 65 4
        54 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1602 ordered_query4359
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 61 4
        16 1 8 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0334 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0282_0093 :
    rowColumnCheck integerGrams directData pair0282 93 = true := by
  apply row_decoded_column integerGrams directData pair0282 pair0093
    93 pair_query0093.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0282 pair0093
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0282 pair0093
      4 24 1 27 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0282.permutations pair_query0093.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0282 pair0093
        282 93 46 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0282 pair_query0093
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 1 27 24
        12 2 10 12 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0269 ordered_query1833
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 1 24
        34 1 4 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query0091
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 1 27 4
        34 1 11 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1609 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0454 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 27 1 4
        12 2 3 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1635 ordered_query0071
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0085 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0282_0282 :
    rowColumnCheck integerGrams directData pair0282 282 = true := by
  apply row_decoded_column integerGrams directData pair0282 pair0282
    282 pair_query0282.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0282 pair0282
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0282 pair0282
      4 24 4 24 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0282.permutations pair_query0282.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0282 pair0282
        282 282 46 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0282 pair_query0282
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 24 24
        0 0 4 24 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query1632
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 24 4 24
        46 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0292 ordered_query0292
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 4 24 4
        46 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1612 ordered_query1612
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 24 4 4
        0 0 24 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1632 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1612 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0282_0343 :
    rowColumnCheck integerGrams directData pair0282 343 = true := by
  apply row_decoded_column integerGrams directData pair0282 pair0343
    343 pair_query0343.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0282 pair0343
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0282 pair0343
      4 24 5 23 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0282.permutations pair_query0343.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0282 pair0343
        282 343 46 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0282 pair_query0343
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 5 23 24
        8 1 1 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0273 ordered_query1565
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 23 5 24
        38 2 1 2 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0291 ordered_query0359
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 5 23 4
        38 2 11 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1613 ordered_query1545
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 23 5 4
        8 1 15 11 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1631 ordered_query0339
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0611 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0282_0407 :
    rowColumnCheck integerGrams directData pair0282 407 = true := by
  apply row_decoded_column integerGrams directData pair0282 pair0407
    407 pair_query0407.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0282 pair0407
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0282 pair0407
      4 24 6 26 0
      0 0 0 0
      pair_query0282.permutations pair_query0407.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0282 pair0407
        282 407 46 3 1 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0282 pair_query0407
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 6 26 24
        136 1 1 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0274 ordered_query1766
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 26 6 24
        166 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0294 ordered_query0426
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 6 26 4
        166 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1614 ordered_query1746
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 26 6 4
        136 1 25 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1634 ordered_query0406
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1011 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0282_0466 :
    rowColumnCheck integerGrams directData pair0282 466 = true := by
  apply row_decoded_column integerGrams directData pair0282 pair0466
    466 pair_query0466.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0282 pair0466
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0282 pair0466
      4 24 7 25 0
      0 0 0 0
      pair_query0282.permutations pair_query0466.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0282 pair0466
        282 466 46 3 1 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0282 pair_query0466
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 7 25 24
        128 1 1 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0275 ordered_query1699
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 25 7 24
        174 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0293 ordered_query0493
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 7 25 4
        174 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1615 ordered_query1679
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 25 7 4
        128 1 35 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1633 ordered_query0473
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1411 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0282_0587 :
    rowColumnCheck integerGrams directData pair0282 587 = true := by
  apply row_decoded_column integerGrams directData pair0282 pair0587
    587 pair_query0587.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0282 pair0587
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0282 pair0587
      4 24 9 29 0
      0 0 0 0
      pair_query0282.permutations pair_query0587.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0282 pair0587
        282 587 46 3 1 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0282 pair_query0587
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 9 29 24
        72 2 24 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0277 ordered_query1967
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0684 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 29 9 24
        102 2 8 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0297 ordered_query0627
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 9 29 4
        102 2 11 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1617 ordered_query1947
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 29 9 4
        72 2 3 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1637 ordered_query0607
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0105 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0282_0808 :
    rowColumnCheck integerGrams directData pair0282 808 = true := by
  apply row_decoded_column integerGrams directData pair0282 pair0808
    808 pair_query0808.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0282 pair0808
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0282 pair0808
      4 24 13 28 0
      0 0 0 0
      pair_query0282.permutations pair_query0808.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0282 pair0808
        282 808 46 3 1 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0282 pair_query0808
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 13 28 24
        76 2 20 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0281 ordered_query1900
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0572 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 28 13 24
        98 2 9 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0296 ordered_query0895
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 13 28 4
        98 2 11 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1621 ordered_query1880
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0326 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 28 13 4
        76 2 3 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1636 ordered_query0875
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0109 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0282_1020 :
    rowColumnCheck integerGrams directData pair0282 1020 = true := by
  apply row_decoded_column integerGrams directData pair0282 pair1020
    1020 pair_query1020.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0282 pair1020
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0282 pair1020
      4 24 17 34 0
      0 0 0 0
      pair_query0282.permutations pair_query1020.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0282 pair1020
        282 1020 46 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0282 pair_query1020
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 17 34 24
        14 3 1 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0285 ordered_query2302
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 17 24
        32 1 4 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query1163
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 17 34 4
        32 1 21 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1625 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0854 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 34 17 4
        14 3 14 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1642 ordered_query1143
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0282_1161 :
    rowColumnCheck integerGrams directData pair0282 1161 = true := by
  apply row_decoded_column integerGrams directData pair0282 pair1161
    1161 pair_query1161.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0282 pair1161
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0282 pair1161
      4 24 20 31 0
      0 0 0 0
      pair_query0282.permutations pair_query1161.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0282 pair1161
        282 1161 46 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0282 pair_query1161
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 31 24
        2 1 4 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query2101
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 31 20 24
        44 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0299 ordered_query1364
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 20 31 4
        44 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1628 ordered_query2081
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 31 20 4
        2 1 21 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1639 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0854 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0283_0158 :
    rowColumnCheck integerGrams directData pair0283 158 = true := by
  apply row_decoded_column integerGrams directData pair0283 pair0158
    158 pair_query0158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0283 pair0158
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0283 pair0158
      4 25 2 27 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0283.permutations pair_query0158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0283 pair0158
        283 158 174 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0283 pair_query0158
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 2 27 25
        140 2 10 12 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0270 ordered_query1834
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 2 25
        34 1 4 2 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query0159
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 2 27 4
        34 1 12 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1677 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 27 2 4
        140 2 3 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1702 ordered_query0138
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0085 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0283_0283 :
    rowColumnCheck integerGrams directData pair0283 283 = true := by
  apply row_decoded_column integerGrams directData pair0283 pair0283
    283 pair_query0283.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0283 pair0283
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0283 pair0283
      4 25 4 25 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0283.permutations pair_query0283.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0283 pair0283
        283 283 174 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0283 pair_query0283
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 25 25
        0 0 4 25 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query1700
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 25 4 25
        174 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0293 ordered_query0293
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 4 25 4
        174 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1679 ordered_query1679
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 25 4 4
        0 0 25 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1700 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1679 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0283_0346 :
    rowColumnCheck integerGrams directData pair0283 346 = true := by
  apply row_decoded_column integerGrams directData pair0283 pair0346
    346 pair_query0346.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0283 pair0346
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0283 pair0346
      4 25 5 26 0
      0 0 0 0
      pair_query0283.permutations pair_query0346.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0283 pair0346
        283 346 174 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0283 pair_query0346
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 5 26 25
        8 1 1 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0273 ordered_query1767
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 26 5 25
        166 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0294 ordered_query0360
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 5 26 4
        166 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1680 ordered_query1746
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 26 5 4
        8 1 25 11 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1701 ordered_query0339
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1011 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0283_0404 :
    rowColumnCheck integerGrams directData pair0283 404 = true := by
  apply row_decoded_column integerGrams directData pair0283 pair0404
    404 pair_query0404.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0283 pair0404
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0283 pair0404
      4 25 6 23 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0283.permutations pair_query0404.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0283 pair0404
        283 404 174 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0283 pair_query0404
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 6 23 25
        136 1 1 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0274 ordered_query1566
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 23 6 25
        38 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0291 ordered_query0427
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 6 23 4
        38 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1681 ordered_query1545
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 23 6 4
        136 1 15 11 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1698 ordered_query0406
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0611 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0283_0465 :
    rowColumnCheck integerGrams directData pair0283 465 = true := by
  apply row_decoded_column integerGrams directData pair0283 pair0465
    465 pair_query0465.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0283 pair0465
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0283 pair0465
      4 25 7 24 0
      0 0 0 0
      pair_query0283.permutations pair_query0465.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0283 pair0465
        283 465 174 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0283 pair_query0465
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 7 24 25
        128 1 1 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0275 ordered_query1633
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 24 7 25
        46 3 1 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0292 ordered_query0494
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 7 24 4
        46 3 9 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1682 ordered_query1612
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 24 7 4
        128 1 25 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1699 ordered_query0473
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1011 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0283_0644 :
    rowColumnCheck integerGrams directData pair0283 644 = true := by
  apply row_decoded_column integerGrams directData pair0283 pair0644
    644 pair_query0644.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0283 pair0644
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0283 pair0644
      4 25 10 29 0
      0 0 0 0
      pair_query0283.permutations pair_query0644.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0283 pair0644
        283 644 174 3 1 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0283 pair_query0644
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 10 29 25
        200 2 24 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0278 ordered_query1968
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0684 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 29 10 25
        102 2 8 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0297 ordered_query0695
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 10 29 4
        102 2 12 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1685 ordered_query1947
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 29 10 4
        200 2 3 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1704 ordered_query0674
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0105 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0283_0861 :
    rowColumnCheck integerGrams directData pair0283 861 = true := by
  apply row_decoded_column integerGrams directData pair0283 pair0861
    861 pair_query0861.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0283 pair0861
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0283 pair0861
      4 25 14 28 0
      0 0 0 0
      pair_query0283.permutations pair_query0861.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0283 pair0861
        283 861 174 3 1 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0283 pair_query0861
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 14 28 25
        204 2 20 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0282 ordered_query1901
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0572 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 28 14 25
        98 2 9 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0296 ordered_query0963
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 14 28 4
        98 2 12 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1689 ordered_query1880
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 28 14 4
        204 2 3 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1703 ordered_query0942
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0109 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0283_1069 :
    rowColumnCheck integerGrams directData pair0283 1069 = true := by
  apply row_decoded_column integerGrams directData pair0283 pair1069
    1069 pair_query1069.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0283 pair1069
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0283 pair1069
      4 25 18 34 0
      0 0 0 0
      pair_query0283.permutations pair_query1069.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0283 pair1069
        283 1069 174 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0283 pair_query1069
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 18 34 25
        142 3 1 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0286 ordered_query2303
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 18 25
        32 1 4 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query1231
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 18 34 4
        32 1 22 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1693 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0894 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 34 18 4
        142 3 14 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1709 ordered_query1210
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
