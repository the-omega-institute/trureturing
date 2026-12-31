/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/ColumnBatches/Batch019
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/ColumnBatches/Batch019.coefficient_0351_0351
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Entries005Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Entries005Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Entries058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0351_0351 :
    rowColumnCheck integerGrams directData pair0351 351 = true := by
  apply row_decoded_column integerGrams directData pair0351 pair0351
    351 pair_query0351.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0351 pair0351
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0351 pair0351
      5 31 5 31 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query0351.permutations pair_query0351.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0351 pair0351
        351 351 36 2 2 2 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query0351 pair_query0351
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 31 31
        0 0 5 31 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query0340 ordered_query2108
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0366 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 31 5 31
        36 2 2 2 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query0366 ordered_query0366
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 5 31 5
        36 2 11 11 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query2082 ordered_query2082
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 31 5 5
        0 0 31 5 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query2108 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2082 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_0351_0413 :
    rowColumnCheck integerGrams directData pair0351 413 = true := by
  apply row_decoded_column integerGrams directData pair0351 pair0413
    413 pair_query0413.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0351 pair0413
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0351 pair0413
      5 31 6 32 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0351.permutations pair_query0413.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0351 pair0413
        351 413 36 2 2 3 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0351 pair_query0413
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 6 32 31
        128 1 31 26 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0341 ordered_query2175
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 32 6 31
        164 3 4 3 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0367 ordered_query0433
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 6 32 5
        164 3 10 9 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2083 ordered_query2149
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 32 6 5
        128 1 36 21 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2109 ordered_query0407
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1461 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0351_0474 :
    rowColumnCheck integerGrams directData pair0351 474 = true := by
  apply row_decoded_column integerGrams directData pair0351 pair0474
    474 pair_query0474.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0351 pair0474
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0351 pair0474
      5 31 7 33 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0351.permutations pair_query0474.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0351 pair0474
        351 474 36 2 2 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0351 pair_query0474
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 7 33 31
        136 1 21 36 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0342 ordered_query2242
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0876 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 33 7 31
        172 3 3 4 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0368 ordered_query0500
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 7 33 5
        172 3 9 10 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2084 ordered_query2216
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 33 7 5
        136 1 26 31 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2110 ordered_query0474
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1071 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0351_0536 :
    rowColumnCheck integerGrams directData pair0351 536 = true := by
  apply row_decoded_column integerGrams directData pair0351 pair0536
    536 pair_query0536.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0351 pair0536
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0351 pair0536
      5 31 8 36 0
      0 0 0 0
      pair_query0351.permutations pair_query0536.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0351 pair0536
        351 536 36 2 2 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0351 pair_query0536
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 8 36 31
        72 2 25 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0343 ordered_query2443
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0713 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 36 8 31
        108 3 5 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0371 ordered_query0567
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 8 36 5
        108 3 8 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2085 ordered_query2417
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 36 8 5
        72 2 4 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2113 ordered_query0541
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0132 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0351_0761 :
    rowColumnCheck integerGrams directData pair0351 761 = true := by
  apply row_decoded_column integerGrams directData pair0351 pair0761
    761 pair_query0761.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0351 pair0761
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0351 pair0761
      5 31 12 35 0
      0 0 0 0
      pair_query0351.permutations pair_query0761.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0351 pair0761
        351 761 36 2 2 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0351 pair_query0761
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 12 35 31
        76 2 21 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0347 ordered_query2376
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0601 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 35 12 31
        104 3 6 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0370 ordered_query0835
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 12 35 5
        104 3 8 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2089 ordered_query2350
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 35 12 5
        76 2 4 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2112 ordered_query0809
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0136 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0351_0963 :
    rowColumnCheck integerGrams directData pair0351 963 = true := by
  apply row_decoded_column integerGrams directData pair0351 pair0963
    963 pair_query0963.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0351 pair0963
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0351 pair0963
      5 31 16 27 0
      0 0 0 0
      pair_query0351.permutations pair_query0963.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0351 pair0963
        351 963 36 2 2 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0351 pair_query0963
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 16 27 31
        14 3 2 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0351 ordered_query1840
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 27 16 31
        42 2 2 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0362 ordered_query1103
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 16 27 5
        42 2 25 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2093 ordered_query1814
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0711 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 27 16 5
        14 3 16 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2104 ordered_query1077
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0295 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0351_1153 :
    rowColumnCheck integerGrams directData pair0351 1153 = true := by
  apply row_decoded_column integerGrams directData pair0351 pair1153
    1153 pair_query1153.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0351 pair1153
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0351 pair1153
      5 31 20 23 0
      0 0 0 0
      pair_query0351.permutations pair_query1153.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0351 pair1153
        351 1153 36 2 2 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0351 pair_query1153
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 20 23 31
        10 2 2 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0355 ordered_query1572
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 23 20 31
        46 3 2 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0358 ordered_query1371
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 20 23 5
        46 3 16 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2097 ordered_query1546
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 23 20 5
        10 2 25 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2100 ordered_query1345
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0711 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0351_1205 :
    rowColumnCheck integerGrams directData pair0351 1205 = true := by
  apply row_decoded_column integerGrams directData pair0351 pair1205
    1205 pair_query1205.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0351 pair1205
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0351 pair1205
      5 31 21 29 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0351.permutations pair_query1205.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0351 pair1205
        351 1205 36 2 2 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0351 pair_query1205
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 21 29 31
        74 3 6 15 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0356 ordered_query1974
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 29 21 31
        110 3 5 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0364 ordered_query1438
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 21 29 5
        110 3 16 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2098 ordered_query1948
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 29 21 5
        74 3 16 12 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2106 ordered_query1412
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0300 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0351_1249 :
    rowColumnCheck integerGrams directData pair0351 1249 = true := by
  apply row_decoded_column integerGrams directData pair0351 pair1249
    1249 pair_query1249.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0351 pair1249
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0351 pair1249
      5 31 22 28 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0351.permutations pair_query1249.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0351 pair1249
        351 1249 36 2 2 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0351 pair_query1249
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 22 28 31
        78 3 5 15 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0357 ordered_query1907
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 28 22 31
        106 3 6 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0363 ordered_query1505
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 22 28 5
        106 3 16 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2099 ordered_query1881
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 28 22 5
        78 3 16 13 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2105 ordered_query1479
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0301 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0351_1932 :
    rowColumnCheck integerGrams directData pair0351 1932 = true := by
  apply row_decoded_column integerGrams directData pair0351 pair1932
    1932 pair_query1932.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0351 pair1932
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0351 pair1932
      5 31 41 46 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0351.permutations pair_query1932.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0351 pair1932
        351 1932 36 2 2 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0351 pair_query1932
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 41 46 31
        9 2 2 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0376 ordered_query3113
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 46 41 31
        45 4 0 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0381 ordered_query2778
        mixed_map045 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 41 46 5
        45 4 1 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2118 ordered_query3087
        mixed_map045 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 46 41 5
        9 2 7 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2123 ordered_query2752
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0207 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0351_2147 :
    rowColumnCheck integerGrams directData pair0351 2147 = true := by
  apply row_decoded_column integerGrams directData pair0351 pair2147
    2147 pair_query2147.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0351 pair2147
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0351 pair2147
      5 31 51 56 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0351.permutations pair_query2147.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0351 pair2147
        351 2147 36 2 2 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0351 pair_query2147
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 51 56 31
        25 2 2 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0386 ordered_query3783
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 56 51 31
        61 4 0 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0391 ordered_query3448
        mixed_map061 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 51 56 5
        61 4 1 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2128 ordered_query3757
        mixed_map061 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 56 51 5
        25 2 7 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2133 ordered_query3422
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0207 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0351_2262 :
    rowColumnCheck integerGrams directData pair0351 2262 = true := by
  apply row_decoded_column integerGrams directData pair0351 pair2262
    2262 pair_query2262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0351 pair2262
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0351 pair2262
      5 31 61 66 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0351.permutations pair_query2262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0351 pair2262
        351 2262 36 2 2 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0351 pair_query2262
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 61 66 31
        24 2 2 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0396 ordered_query4453
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 66 61 31
        60 4 0 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0401 ordered_query4118
        First066Data.first066_mixed_map060 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 61 66 5
        60 4 1 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2138 ordered_query4427
        First066Data.first066_mixed_map060 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 66 61 5
        24 2 7 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2143 ordered_query4092
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0207 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0352_0229 :
    rowColumnCheck integerGrams directData pair0352 229 = true := by
  apply row_decoded_column integerGrams directData pair0352 pair0229
    229 pair_query0229.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0352 pair0229
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0352 pair0229
      5 32 3 34 0
      0 0 0 0
      pair_query0352.permutations pair_query0229.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0352 pair0229
        352 229 164 3 4 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0352 pair_query0229
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 3 34 32
        140 2 18 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0338 ordered_query2310
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0517 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 34 3 32
        40 2 2 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0369 ordered_query0233
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 3 34 5
        40 2 18 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2147 ordered_query2283
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0515 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 34 3 5
        140 2 4 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2178 ordered_query0206
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0121 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0352_0291 :
    rowColumnCheck integerGrams directData pair0352 291 = true := by
  apply row_decoded_column integerGrams directData pair0352 pair0291
    291 pair_query0291.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0352 pair0291
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0352 pair0291
      5 32 4 33 0
      0 0 0 0
      pair_query0352.permutations pair_query0291.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0352 pair0291
        352 291 164 3 4 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0352 pair_query0291
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 4 33 32
        8 1 11 36 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0339 ordered_query2243
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0476 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 33 4 32
        172 3 3 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0368 ordered_query0300
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 4 33 5
        172 3 8 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2148 ordered_query2216
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 33 4 5
        8 1 26 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2177 ordered_query0273
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1041 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0352_0352 :
    rowColumnCheck integerGrams directData pair0352 352 = true := by
  apply row_decoded_column integerGrams directData pair0352 pair0352
    352 pair_query0352.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0352 pair0352
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0352 pair0352
      5 32 5 32 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0352.permutations pair_query0352.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0352 pair0352
        352 352 164 3 4 4 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0352 pair_query0352
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 32 32
        0 0 5 32 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0340 ordered_query2176
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0367 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 32 5 32
        164 3 4 4 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0367 ordered_query0367
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 5 32 5
        164 3 9 9 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2149 ordered_query2149
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 32 5 5
        0 0 32 5 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2176 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2149 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0352_0412 :
    rowColumnCheck integerGrams directData pair0352 412 = true := by
  apply row_decoded_column integerGrams directData pair0352 pair0412
    412 pair_query0412.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0352 pair0412
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0352 pair0412
      5 32 6 31 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0352.permutations pair_query0412.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0352 pair0412
        352 412 164 3 4 3 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0352 pair_query0412
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 6 31 32
        128 1 31 36 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0341 ordered_query2109
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 31 6 32
        36 2 2 3 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0366 ordered_query0434
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 6 31 5
        36 2 12 11 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2150 ordered_query2082
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 31 6 5
        128 1 26 21 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2175 ordered_query0407
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1061 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0352_0471 :
    rowColumnCheck integerGrams directData pair0352 471 = true := by
  apply row_decoded_column integerGrams directData pair0352 pair0471
    471 pair_query0471.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0352 pair0471
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0352 pair0471
      5 32 7 30 0
      0 0 0 0
      pair_query0352.permutations pair_query0471.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0352 pair0471
        352 471 164 3 4 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0352 pair_query0471
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 7 30 32
        136 1 21 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0342 ordered_query2042
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0846 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 30 7 32
        44 3 2 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0365 ordered_query0501
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 7 30 5
        44 3 9 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2151 ordered_query2015
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 30 7 5
        136 1 16 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2174 ordered_query0474
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0671 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0352_0707 :
    rowColumnCheck integerGrams directData pair0352 707 = true := by
  apply row_decoded_column integerGrams directData pair0352 pair0707
    707 pair_query0707.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0352 pair0707
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0352 pair0707
      5 32 11 36 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0352.permutations pair_query0707.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0352 pair0707
        352 707 164 3 4 5 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0352 pair_query0707
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 11 36 32
        200 2 26 13 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0346 ordered_query2444
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0741 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 36 11 32
        108 3 5 4 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0371 ordered_query0769
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 11 36 5
        108 3 9 13 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2155 ordered_query2417
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 36 11 5
        200 2 4 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2180 ordered_query0742
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0135 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0352_0920 :
    rowColumnCheck integerGrams directData pair0352 920 = true := by
  apply row_decoded_column integerGrams directData pair0352 pair0920
    920 pair_query0920.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0352 pair0920
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0352 pair0920
      5 32 15 35 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0352.permutations pair_query0920.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0352 pair0920
        352 920 164 3 4 6 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0352 pair_query0920
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 15 35 32
        204 2 22 13 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0350 ordered_query2377
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0629 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 35 15 32
        104 3 6 4 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0370 ordered_query1037
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 15 35 5
        104 3 9 12 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2159 ordered_query2350
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 35 15 5
        204 2 4 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2179 ordered_query1010
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0139 (by decide +kernel))
  · exact scalar056_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
