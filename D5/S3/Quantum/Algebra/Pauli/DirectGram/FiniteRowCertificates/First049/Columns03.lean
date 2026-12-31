/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First049/Columns03
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_2107_1782 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First049/Columns03.coefficient_2107_1782
   digest: Exact coefficient_2107_1782 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2107_1782 :
    rowColumnCheck integerGrams directData pair2107 1782 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1782
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1782
      49 49 36 36 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2107.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1782
        2107 1782 0 0 49 36 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 36 36 49
        249 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3319 ordered_query2461
        mixed_map249 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2107_1813 :
    rowColumnCheck integerGrams directData pair2107 1813 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1813
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1813
      49 49 37 37 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2107.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1813
        2107 1813 0 0 49 37 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 37 37 49
        152 2 21 24 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3320 ordered_query2528
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2107_1843 :
    rowColumnCheck integerGrams directData pair2107 1843 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1843
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1843
      49 49 38 38 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2107.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1843
        2107 1843 0 0 49 38 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 38 38 49
        144 2 22 27 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3321 ordered_query2595
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2107_1872 :
    rowColumnCheck integerGrams directData pair2107 1872 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1872
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1872
      49 49 39 39 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2107.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1872
        2107 1872 0 0 49 39 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 39 49
        16 1 22 32 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3322 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0912 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2107_1900 :
    rowColumnCheck integerGrams directData pair2107 1900 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1900
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1900
      49 49 40 40 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2107.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1900
        2107 1900 0 0 49 40 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 40 40 49
        24 2 22 27 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3323 ordered_query2729
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2107_1927 :
    rowColumnCheck integerGrams directData pair2107 1927 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1927
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1927
      49 49 41 41 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1927
        2107 1927 0 0 49 41 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3324 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 41 41 49
        156 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3324 ordered_query2796
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_1953 :
    rowColumnCheck integerGrams directData pair2107 1953 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1953
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1953
      49 49 42 42 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1953
        2107 1953 0 0 49 42 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3325 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 42 42 49
        220 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3325 ordered_query2863
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_1978 :
    rowColumnCheck integerGrams directData pair2107 1978 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1978
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1978
      49 49 43 43 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1978
        2107 1978 0 0 49 43 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3326 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 43 43 49
        216 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3326 ordered_query2930
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_2002 :
    rowColumnCheck integerGrams directData pair2107 2002 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair2002
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair2002
      49 49 44 44 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair2002
        2107 2002 0 0 49 44 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 44 44 49
        154 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3327 ordered_query2997
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_2025 :
    rowColumnCheck integerGrams directData pair2107 2025 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair2025
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair2025
      49 49 45 45 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair2025
        2107 2025 0 0 49 45 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3328 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 45 45 49
        186 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3328 ordered_query3064
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_2047 :
    rowColumnCheck integerGrams directData pair2107 2047 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair2047
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair2047
      49 49 46 46 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair2047
        2107 2047 0 0 49 46 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 46 46 49
        184 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3329 ordered_query3131
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_2068 :
    rowColumnCheck integerGrams directData pair2107 2068 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair2068
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair2068
      49 49 47 47 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2107.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair2068
        2107 2068 0 0 49 47 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3330 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 47 47 49
        136 1 18 8 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3330 ordered_query3198
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0728 (by decide +kernel))
  · exact scalar065_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
