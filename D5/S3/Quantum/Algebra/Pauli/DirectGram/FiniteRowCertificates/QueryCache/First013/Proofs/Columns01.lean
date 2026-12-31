/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First013/Proofs/Columns01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_0793_0738 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First013/Proofs/Columns01.coefficient_0793_0738
   digest: Exact coefficient_0793_0738 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0793_0738 :
    rowColumnCheck integerGrams directData pair0793 738 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair0738
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair0738
      13 13 12 12 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0793.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair0738
        793 738 0 0 13 12 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0883 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 12 12 13
        8 1 13 3 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0883 ordered_query0817
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0523 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0793_0793 :
    rowColumnCheck integerGrams directData pair0793 793 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair0793
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair0793
      13 13 13 13 128695636848020381690104523970
      38362529847845864109895476030
      pair_query0793.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair0793
        793 793 0 0 13 13 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0884 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 13 13 13
        0 0 13 13 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query0884 ordered_query0884
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0884 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_0793_0847 :
    rowColumnCheck integerGrams directData pair0793 847 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair0847
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair0847
      13 13 14 14 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query0793.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair0847
        793 847 0 0 13 14 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0885 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 14 14 13
        128 1 33 23 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query0885 ordered_query0951
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1343 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_0793_0900 :
    rowColumnCheck integerGrams directData pair0793 900 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair0900
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair0900
      13 13 15 15 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query0793.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair0900
        793 900 0 0 13 15 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0886 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 15 15 13
        136 1 23 33 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query0886 ordered_query1018
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0953 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_0793_0952 :
    rowColumnCheck integerGrams directData pair0793 952 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair0952
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair0952
      13 13 16 16 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0793.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair0952
        793 952 0 0 13 16 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0887 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 16 16 13
        74 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0887 ordered_query1085
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0793_1003 :
    rowColumnCheck integerGrams directData pair0793 1003 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair1003
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair1003
      13 13 17 17 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0793.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair1003
        793 1003 0 0 13 17 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0888 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 17 17 13
        66 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0888 ordered_query1152
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0793_1053 :
    rowColumnCheck integerGrams directData pair0793 1053 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair1053
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair1053
      13 13 18 18 234991000459037721666828060
      23630461384664711678333171940
      pair_query0793.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair1053
        793 1053 0 0 13 18 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0889 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 18 18 13
        194 3 4 9 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0889 ordered_query1219
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0081 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0793_1102 :
    rowColumnCheck integerGrams directData pair0793 1102 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair1102
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair1102
      13 13 19 19 234991000459037721666828060
      23630461384664711678333171940
      pair_query0793.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair1102
        793 1102 0 0 13 19 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0890 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 19 19 13
        202 3 3 10 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0890 ordered_query1286
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0793_1150 :
    rowColumnCheck integerGrams directData pair0793 1150 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair1150
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair1150
      13 13 20 20 234991000459037721666828060
      23630461384664711678333171940
      pair_query0793.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair1150
        793 1150 0 0 13 20 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0891 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 20 20 13
        78 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0891 ordered_query1353
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0793_1197 :
    rowColumnCheck integerGrams directData pair0793 1197 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair1197
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair1197
      13 13 21 21 234991000459037721666828060
      23630461384664711678333171940
      pair_query0793.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair1197
        793 1197 0 0 13 21 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0892 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 21 21 13
        14 3 6 12 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0892 ordered_query1420
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0793_1243 :
    rowColumnCheck integerGrams directData pair0793 1243 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair1243
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair1243
      13 13 22 22 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0793.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair1243
        793 1243 0 0 13 22 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0893 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 22 22 13
        10 2 4 13 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0893 ordered_query1487
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0125 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0793_1288 :
    rowColumnCheck integerGrams directData pair0793 1288 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair1288
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair1288
      13 13 23 23 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0793.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair1288
        793 1288 0 0 13 23 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0894 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 23 23 13
        106 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0894 ordered_query1554
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
