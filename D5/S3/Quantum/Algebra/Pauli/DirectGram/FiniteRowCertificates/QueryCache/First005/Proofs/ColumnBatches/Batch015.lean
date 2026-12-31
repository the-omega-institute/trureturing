/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/ColumnBatches/Batch015
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/ColumnBatches/Batch015.coefficient_0343_1161
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Entries005Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.MapsAndSupport020
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Entries058Part01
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

theorem coefficient_0343_1161 :
    rowColumnCheck integerGrams directData pair0343 1161 = true := by
  apply row_decoded_column integerGrams directData pair0343 pair1161
    1161 pair_query1161.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0343 pair1161
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0343 pair1161
      5 23 20 31 0
      0 0 0 0
      pair_query0343.permutations pair_query1161.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0343 pair1161
        343 1161 46 3 2 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0343 pair_query1161
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 20 31 23
        10 2 2 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0355 ordered_query2100
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 31 20 23
        36 2 2 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0366 ordered_query1363
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 20 31 5
        36 2 20 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1561 ordered_query2082
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 31 20 5
        10 2 20 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1572 ordered_query1345
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0344_0027 :
    rowColumnCheck integerGrams directData pair0344 27 = true := by
  apply row_decoded_column integerGrams directData pair0344 pair0027
    27 pair_query0027.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair0027
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0344 pair0027
      5 24 0 27 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query0344.permutations pair_query0027.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0344 pair0027
        344 27 38 2 2 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query0344 pair_query0027
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 0 27 24
        12 2 17 12 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query0335 ordered_query1833
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0488 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 27 0 24
        42 2 2 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query0362 ordered_query0024
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 0 27 5
        42 2 17 11 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1608 ordered_query1814
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0487 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 27 0 5
        12 2 3 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1635 ordered_query0005
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0084 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_0344_0281 :
    rowColumnCheck integerGrams directData pair0344 281 = true := by
  apply row_decoded_column integerGrams directData pair0344 pair0281
    281 pair_query0281.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair0281
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0344 pair0281
      5 24 4 23 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0344.permutations pair_query0281.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0344 pair0281
        344 281 38 2 2 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0344 pair_query0281
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 4 23 24
        8 1 11 5 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0339 ordered_query1565
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 23 4 24
        46 3 2 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0358 ordered_query0292
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 4 23 5
        46 3 8 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1612 ordered_query1546
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 23 4 5
        8 1 15 1 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1631 ordered_query0273
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0601 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0344_0344 :
    rowColumnCheck integerGrams directData pair0344 344 = true := by
  apply row_decoded_column integerGrams directData pair0344 pair0344
    344 pair_query0344.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair0344
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0344 pair0344
      5 24 5 24 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query0344.permutations pair_query0344.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0344 pair0344
        344 344 38 2 2 2 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query0344 pair_query0344
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 24 24
        0 0 5 24 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query0340 ordered_query1632
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 24 5 24
        38 2 2 2 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query0359 ordered_query0359
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 5 24 5
        38 2 11 11 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1613 ordered_query1613
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 24 5 5
        0 0 24 5 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1632 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1613 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_0344_0406 :
    rowColumnCheck integerGrams directData pair0344 406 = true := by
  apply row_decoded_column integerGrams directData pair0344 pair0406
    406 pair_query0406.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair0406
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0344 pair0406
      5 24 6 25 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0344.permutations pair_query0406.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0344 pair0406
        344 406 38 2 2 3 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0344 pair_query0406
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 6 25 24
        128 1 31 25 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0341 ordered_query1699
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 25 6 24
        166 3 4 3 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0360 ordered_query0426
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 6 25 5
        166 3 10 9 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1614 ordered_query1680
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 25 6 5
        128 1 35 21 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1633 ordered_query0407
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1421 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0344_0467 :
    rowColumnCheck integerGrams directData pair0344 467 = true := by
  apply row_decoded_column integerGrams directData pair0344 pair0467
    467 pair_query0467.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair0467
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0344 pair0467
      5 24 7 26 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0344.permutations pair_query0467.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0344 pair0467
        344 467 38 2 2 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0344 pair_query0467
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 7 26 24
        136 1 21 35 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0342 ordered_query1766
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0875 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 26 7 24
        174 3 3 4 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0361 ordered_query0493
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 7 26 5
        174 3 9 10 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1615 ordered_query1747
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 26 7 5
        136 1 25 31 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1634 ordered_query0474
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1031 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0344_0529 :
    rowColumnCheck integerGrams directData pair0344 529 = true := by
  apply row_decoded_column integerGrams directData pair0344 pair0529
    529 pair_query0529.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair0529
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0344 pair0529
      5 24 8 29 0
      0 0 0 0
      pair_query0344.permutations pair_query0529.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0344 pair0529
        344 529 38 2 2 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0344 pair_query0529
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 8 29 24
        72 2 25 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0343 ordered_query1967
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0712 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 29 8 24
        110 3 5 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0364 ordered_query0560
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 8 29 5
        110 3 8 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1616 ordered_query1948
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 29 8 5
        72 2 3 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1637 ordered_query0541
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0104 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0344_0754 :
    rowColumnCheck integerGrams directData pair0344 754 = true := by
  apply row_decoded_column integerGrams directData pair0344 pair0754
    754 pair_query0754.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair0754
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0344 pair0754
      5 24 12 28 0
      0 0 0 0
      pair_query0344.permutations pair_query0754.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0344 pair0754
        344 754 38 2 2 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0344 pair_query0754
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 12 28 24
        76 2 21 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0347 ordered_query1900
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0600 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 28 12 24
        106 3 6 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0363 ordered_query0828
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 12 28 5
        106 3 8 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1620 ordered_query1881
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 28 12 5
        76 2 3 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1636 ordered_query0809
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0108 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0344_0970 :
    rowColumnCheck integerGrams directData pair0344 970 = true := by
  apply row_decoded_column integerGrams directData pair0344 pair0970
    970 pair_query0970.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair0970
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0344 pair0970
      5 24 16 34 0
      0 0 0 0
      pair_query0344.permutations pair_query0970.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0344 pair0970
        344 970 38 2 2 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0344 pair_query0970
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 16 34 24
        14 3 2 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0351 ordered_query2302
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 34 16 24
        40 2 2 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0369 ordered_query1096
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 16 34 5
        40 2 21 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1624 ordered_query2283
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0599 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 34 16 5
        14 3 14 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1642 ordered_query1077
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0259 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0344_1160 :
    rowColumnCheck integerGrams directData pair0344 1160 = true := by
  apply row_decoded_column integerGrams directData pair0344 pair1160
    1160 pair_query1160.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair1160
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0344 pair1160
      5 24 20 30 0
      0 0 0 0
      pair_query0344.permutations pair_query1160.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0344 pair1160
        344 1160 38 2 2 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0344 pair_query1160
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 20 30 24
        10 2 2 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0355 ordered_query2034
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 30 20 24
        44 3 2 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0365 ordered_query1364
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 20 30 5
        44 3 14 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1628 ordered_query2015
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 30 20 5
        10 2 21 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1638 ordered_query1345
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0599 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0344_1212 :
    rowColumnCheck integerGrams directData pair0344 1212 = true := by
  apply row_decoded_column integerGrams directData pair0344 pair1212
    1212 pair_query1212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair1212
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0344 pair1212
      5 24 21 36 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0344.permutations pair_query1212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0344 pair1212
        344 1212 38 2 2 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0344 pair_query1212
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 21 36 24
        74 3 6 17 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0356 ordered_query2436
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 36 21 24
        108 3 5 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0371 ordered_query1431
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 21 36 5
        108 3 14 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1629 ordered_query2417
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 36 21 5
        74 3 14 12 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1644 ordered_query1412
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0264 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0344_1256 :
    rowColumnCheck integerGrams directData pair0344 1256 = true := by
  apply row_decoded_column integerGrams directData pair0344 pair1256
    1256 pair_query1256.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair1256
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0344 pair1256
      5 24 22 35 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0344.permutations pair_query1256.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0344 pair1256
        344 1256 38 2 2 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0344 pair_query1256
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 22 35 24
        78 3 5 17 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0357 ordered_query2369
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 35 22 24
        104 3 6 17 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0370 ordered_query1498
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 22 35 5
        104 3 14 12 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1630 ordered_query2350
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 35 22 5
        78 3 14 13 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1643 ordered_query1479
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0265 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0344_1931 :
    rowColumnCheck integerGrams directData pair0344 1931 = true := by
  apply row_decoded_column integerGrams directData pair0344 pair1931
    1931 pair_query1931.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair1931
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0344 pair1931
      5 24 41 45 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0344.permutations pair_query1931.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0344 pair1931
        344 1931 38 2 2 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0344 pair_query1931
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 41 45 24
        9 2 2 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0376 ordered_query3039
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 45 41 24
        47 4 0 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0380 ordered_query2771
        mixed_map047 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 41 45 5
        47 4 1 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1649 ordered_query3020
        mixed_map047 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 45 41 5
        9 2 6 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1653 ordered_query2752
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0179 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0344_2146 :
    rowColumnCheck integerGrams directData pair0344 2146 = true := by
  apply row_decoded_column integerGrams directData pair0344 pair2146
    2146 pair_query2146.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair2146
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0344 pair2146
      5 24 51 55 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0344.permutations pair_query2146.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0344 pair2146
        344 2146 38 2 2 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0344 pair_query2146
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 51 55 24
        25 2 2 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0386 ordered_query3709
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 55 51 24
        63 4 0 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0390 ordered_query3441
        mixed_map063 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 51 55 5
        63 4 1 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1659 ordered_query3690
        mixed_map063 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 55 51 5
        25 2 6 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1663 ordered_query3422
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0179 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0344_2261 :
    rowColumnCheck integerGrams directData pair0344 2261 = true := by
  apply row_decoded_column integerGrams directData pair0344 pair2261
    2261 pair_query2261.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair2261
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0344 pair2261
      5 24 61 65 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0344.permutations pair_query2261.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0344 pair2261
        344 2261 38 2 2 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0344 pair_query2261
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 61 65 24
        24 2 2 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0396 ordered_query4379
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 65 61 24
        62 4 0 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0400 ordered_query4111
        mixed_map062 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 61 65 5
        62 4 1 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1669 ordered_query4360
        mixed_map062 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 65 61 5
        24 2 6 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1673 ordered_query4092
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0179 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0345_0222 :
    rowColumnCheck integerGrams directData pair0345 222 = true := by
  apply row_decoded_column integerGrams directData pair0345 pair0222
    222 pair_query0222.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0345 pair0222
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0345 pair0222
      5 25 3 27 0
      0 0 0 0
      pair_query0345.permutations pair_query0222.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0345 pair0222
        345 222 166 3 4 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0345 pair_query0222
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 3 27 25
        140 2 18 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0338 ordered_query1834
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0516 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 27 3 25
        42 2 2 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0362 ordered_query0226
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 3 27 5
        42 2 18 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1678 ordered_query1814
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0515 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 27 3 5
        140 2 3 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1702 ordered_query0206
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0093 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0345_0284 :
    rowColumnCheck integerGrams directData pair0345 284 = true := by
  apply row_decoded_column integerGrams directData pair0345 pair0284
    284 pair_query0284.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0345 pair0284
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0345 pair0284
      5 25 4 26 0
      0 0 0 0
      pair_query0345.permutations pair_query0284.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0345 pair0284
        345 284 166 3 4 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0345 pair_query0284
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 4 26 25
        8 1 11 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0339 ordered_query1767
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0475 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 26 4 25
        174 3 3 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0361 ordered_query0293
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 4 26 5
        174 3 8 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1679 ordered_query1747
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 26 4 5
        8 1 25 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1701 ordered_query0273
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1001 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0345_0345 :
    rowColumnCheck integerGrams directData pair0345 345 = true := by
  apply row_decoded_column integerGrams directData pair0345 pair0345
    345 pair_query0345.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0345 pair0345
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0345 pair0345
      5 25 5 25 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0345.permutations pair_query0345.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0345 pair0345
        345 345 166 3 4 4 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0345 pair_query0345
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 25 25
        0 0 5 25 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0340 ordered_query1700
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 25 5 25
        166 3 4 4 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0360 ordered_query0360
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 5 25 5
        166 3 9 9 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1680 ordered_query1680
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 25 5 5
        0 0 25 5 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1700 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1680 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0345_0405 :
    rowColumnCheck integerGrams directData pair0345 405 = true := by
  apply row_decoded_column integerGrams directData pair0345 pair0405
    405 pair_query0405.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0345 pair0405
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0345 pair0405
      5 25 6 24 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0345.permutations pair_query0405.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0345 pair0405
        345 405 166 3 4 3 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0345 pair_query0405
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 6 24 25
        128 1 31 35 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0341 ordered_query1633
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 24 6 25
        38 2 2 3 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0359 ordered_query0427
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 6 24 5
        38 2 12 11 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1681 ordered_query1613
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 24 6 5
        128 1 25 21 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1699 ordered_query0407
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1021 (by decide +kernel))
  · exact scalar036_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
