/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First015/Proofs/Columns01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_0900_0738 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First015/Proofs/Columns01.coefficient_0900_0738
   digest: Exact coefficient_0900_0738 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0900_0738 :
    rowColumnCheck integerGrams directData pair0900 738 = true := by
  apply row_decoded_column integerGrams directData pair0900 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair0738
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0900 pair0738
      15 15 12 12 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0900.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0900 pair0738
        900 738 0 0 15 12 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0900 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 12 12 15
        128 1 13 3 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1017 ordered_query0819
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0523 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0900_0793 :
    rowColumnCheck integerGrams directData pair0900 793 = true := by
  apply row_decoded_column integerGrams directData pair0900 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair0793
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0900 pair0793
      15 15 13 13 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query0900.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0900 pair0793
        900 793 0 0 15 13 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query0900 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 13 13 15
        136 1 33 23 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1018 ordered_query0886
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1343 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_0900_0847 :
    rowColumnCheck integerGrams directData pair0900 847 = true := by
  apply row_decoded_column integerGrams directData pair0900 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair0847
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0900 pair0847
      15 15 14 14 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query0900.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0900 pair0847
        900 847 0 0 15 14 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query0900 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 14 14 15
        8 1 33 23 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1019 ordered_query0953
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1343 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_0900_0900 :
    rowColumnCheck integerGrams directData pair0900 900 = true := by
  apply row_decoded_column integerGrams directData pair0900 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair0900
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0900 pair0900
      15 15 15 15 128695636848020381690104523970
      38362529847845864109895476030
      pair_query0900.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0900 pair0900
        900 900 0 0 15 15 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query0900 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 15 15 15
        0 0 15 15 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query1020 ordered_query1020
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1020 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_0900_0952 :
    rowColumnCheck integerGrams directData pair0900 952 = true := by
  apply row_decoded_column integerGrams directData pair0900 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair0952
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0900 pair0952
      15 15 16 16 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0900.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0900 pair0952
        900 952 0 0 15 16 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0900 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 16 16 15
        194 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1021 ordered_query1087
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0900_1003 :
    rowColumnCheck integerGrams directData pair0900 1003 = true := by
  apply row_decoded_column integerGrams directData pair0900 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1003
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0900 pair1003
      15 15 17 17 234991000459037721666828060
      23630461384664711678333171940
      pair_query0900.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0900 pair1003
        900 1003 0 0 15 17 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0900 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 17 17 15
        202 3 4 9 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1022 ordered_query1154
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0081 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0900_1053 :
    rowColumnCheck integerGrams directData pair0900 1053 = true := by
  apply row_decoded_column integerGrams directData pair0900 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1053
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0900 pair1053
      15 15 18 18 234991000459037721666828060
      23630461384664711678333171940
      pair_query0900.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0900 pair1053
        900 1053 0 0 15 18 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0900 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 18 18 15
        74 3 4 9 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1023 ordered_query1221
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0081 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0900_1102 :
    rowColumnCheck integerGrams directData pair0900 1102 = true := by
  apply row_decoded_column integerGrams directData pair0900 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1102
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0900 pair1102
      15 15 19 19 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0900.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0900 pair1102
        900 1102 0 0 15 19 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0900 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 19 19 15
        66 2 4 13 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1024 ordered_query1288
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0125 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0900_1150 :
    rowColumnCheck integerGrams directData pair0900 1150 = true := by
  apply row_decoded_column integerGrams directData pair0900 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1150
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0900 pair1150
      15 15 20 20 234991000459037721666828060
      23630461384664711678333171940
      pair_query0900.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0900 pair1150
        900 1150 0 0 15 20 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0900 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 20 20 15
        198 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1025 ordered_query1355
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0900_1197 :
    rowColumnCheck integerGrams directData pair0900 1197 = true := by
  apply row_decoded_column integerGrams directData pair0900 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1197
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0900 pair1197
      15 15 21 21 234991000459037721666828060
      23630461384664711678333171940
      pair_query0900.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0900 pair1197
        900 1197 0 0 15 21 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0900 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 21 21 15
        134 3 6 12 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1026 ordered_query1422
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0900_1243 :
    rowColumnCheck integerGrams directData pair0900 1243 = true := by
  apply row_decoded_column integerGrams directData pair0900 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1243
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0900 pair1243
      15 15 22 22 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0900.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0900 pair1243
        900 1243 0 0 15 22 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0900 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 22 22 15
        130 2 4 13 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1027 ordered_query1489
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0125 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0900_1288 :
    rowColumnCheck integerGrams directData pair0900 1288 = true := by
  apply row_decoded_column integerGrams directData pair0900 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1288
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0900 pair1288
      15 15 23 23 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0900.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0900 pair1288
        900 1288 0 0 15 23 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0900 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 23 23 15
        226 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1028 ordered_query1556
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
