/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First064/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First064/ColumnBatches/Batch001.coefficient_2272_1717
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2272_1717 :
    rowColumnCheck integerGrams directData pair2272 1717 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair1717
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair1717
      64 64 34 34 234991000459037721666828060
      23630461384664711678333171940
      pair_query2272.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair1717
        2272 1717 0 0 64 34 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 34 34 64
        54 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4322 ordered_query2342
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2272_1750 :
    rowColumnCheck integerGrams directData pair2272 1750 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair1750
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair1750
      64 64 35 35 234991000459037721666828060
      23630461384664711678333171940
      pair_query2272.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair1750
        2272 1750 0 0 64 35 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 35 35 64
        118 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4323 ordered_query2409
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2272_1782 :
    rowColumnCheck integerGrams directData pair2272 1782 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair1782
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair1782
      64 64 36 36 234991000459037721666828060
      23630461384664711678333171940
      pair_query2272.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair1782
        2272 1782 0 0 64 36 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4324 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 36 36 64
        114 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4324 ordered_query2476
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2272_1813 :
    rowColumnCheck integerGrams directData pair2272 1813 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair1813
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair1813
      64 64 37 37 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2272.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair1813
        2272 1813 0 0 64 37 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4325 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 37 37 64
        19 2 25 20 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query4325 ordered_query2543
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2272_1843 :
    rowColumnCheck integerGrams directData pair2272 1843 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair1843
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair1843
      64 64 38 38 234991000459037721666828060
      23630461384664711678333171940
      pair_query2272.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair1843
        2272 1843 0 0 64 38 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4326 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 38 38 64
        27 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4326 ordered_query2610
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2272_1872 :
    rowColumnCheck integerGrams directData pair2272 1872 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair1872
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair1872
      64 64 39 39 234991000459037721666828060
      23630461384664711678333171940
      pair_query2272.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair1872
        2272 1872 0 0 64 39 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 39 39 64
        155 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4327 ordered_query2677
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2272_1900 :
    rowColumnCheck integerGrams directData pair2272 1900 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair1900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair1900
      64 64 40 40 234991000459037721666828060
      23630461384664711678333171940
      pair_query2272.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair1900
        2272 1900 0 0 64 40 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4328 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 40 40 64
        147 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4328 ordered_query2744
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2272_1927 :
    rowColumnCheck integerGrams directData pair2272 1927 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair1927
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair1927
      64 64 41 41 234991000459037721666828060
      23630461384664711678333171940
      pair_query2272.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair1927
        2272 1927 0 0 64 41 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 41 41 64
        23 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4329 ordered_query2811
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2272_1953 :
    rowColumnCheck integerGrams directData pair2272 1953 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair1953
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair1953
      64 64 42 42 234991000459037721666828060
      23630461384664711678333171940
      pair_query2272.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair1953
        2272 1953 0 0 64 42 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4330 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 42 42 64
        87 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4330 ordered_query2878
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2272_1978 :
    rowColumnCheck integerGrams directData pair2272 1978 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair1978
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair1978
      64 64 43 43 234991000459037721666828060
      23630461384664711678333171940
      pair_query2272.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair1978
        2272 1978 0 0 64 43 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4331 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 43 43 64
        83 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4331 ordered_query2945
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2272_2002 :
    rowColumnCheck integerGrams directData pair2272 2002 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair2002
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair2002
      64 64 44 44 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2272.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair2002
        2272 2002 0 0 64 44 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4332 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 44 44 64
        17 1 37 27 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4332 ordered_query3012
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1507 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2272_2025 :
    rowColumnCheck integerGrams directData pair2272 2025 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair2025
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair2025
      64 64 45 45 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2272.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair2025
        2272 2025 0 0 64 45 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 45 45 64
        49 2 27 22 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query4333 ordered_query3079
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2272_2047 :
    rowColumnCheck integerGrams directData pair2272 2047 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair2047
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair2047
      64 64 46 46 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2272.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair2047
        2272 2047 0 0 64 46 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4334 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 46 46 64
        51 2 26 23 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query4334 ordered_query3146
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2272_2068 :
    rowColumnCheck integerGrams directData pair2272 2068 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair2068
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair2068
      64 64 47 47 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2272.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair2068
        2272 2068 0 0 64 47 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4335 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 47 47 64
        3 2 25 20 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query4335 ordered_query3213
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2272_2088 :
    rowColumnCheck integerGrams directData pair2272 2088 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair2088
    2088 pair_query2088.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair2088
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair2088
      64 64 48 48 234991000459037721666828060
      23630461384664711678333171940
      pair_query2272.permutations pair_query2088.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair2088
        2272 2088 0 0 64 48 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query2088
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4336 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 48 48 64
        11 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4336 ordered_query3280
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2272_2107 :
    rowColumnCheck integerGrams directData pair2272 2107 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair2107
    2107 pair_query2107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair2107
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair2107
      64 64 49 49 234991000459037721666828060
      23630461384664711678333171940
      pair_query2272.permutations pair_query2107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair2107
        2272 2107 0 0 64 49 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query2107
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4337 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 49 49 64
        139 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4337 ordered_query3347
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2272_2125 :
    rowColumnCheck integerGrams directData pair2272 2125 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair2125
    2125 pair_query2125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair2125
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair2125
      64 64 50 50 234991000459037721666828060
      23630461384664711678333171940
      pair_query2272.permutations pair_query2125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair2125
        2272 2125 0 0 64 50 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query2125
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4338 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 50 50 64
        131 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4338 ordered_query3414
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2272_2142 :
    rowColumnCheck integerGrams directData pair2272 2142 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair2142
    2142 pair_query2142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair2142
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair2142
      64 64 51 51 234991000459037721666828060
      23630461384664711678333171940
      pair_query2272.permutations pair_query2142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair2142
        2272 2142 0 0 64 51 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query2142
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4339 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 51 51 64
        7 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4339 ordered_query3481
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2272_2158 :
    rowColumnCheck integerGrams directData pair2272 2158 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair2158
    2158 pair_query2158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair2158
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair2158
      64 64 52 52 234991000459037721666828060
      23630461384664711678333171940
      pair_query2272.permutations pair_query2158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair2158
        2272 2158 0 0 64 52 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query2158
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 52 52 64
        71 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4340 ordered_query3548
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2272_2173 :
    rowColumnCheck integerGrams directData pair2272 2173 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair2173
    2173 pair_query2173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair2173
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair2173
      64 64 53 53 234991000459037721666828060
      23630461384664711678333171940
      pair_query2272.permutations pair_query2173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair2173
        2272 2173 0 0 64 53 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query2173
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 53 53 64
        67 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4341 ordered_query3615
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2272_2187 :
    rowColumnCheck integerGrams directData pair2272 2187 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair2187
    2187 pair_query2187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair2187
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair2187
      64 64 54 54 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2272.permutations pair_query2187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair2187
        2272 2187 0 0 64 54 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query2187
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4342 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 54 54 64
        1 1 37 27 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4342 ordered_query3682
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1507 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2272_2200 :
    rowColumnCheck integerGrams directData pair2272 2200 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair2200
    2200 pair_query2200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair2200
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair2200
      64 64 55 55 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2272.permutations pair_query2200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair2200
        2272 2200 0 0 64 55 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query2200
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4343 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 55 55 64
        33 2 27 22 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query4343 ordered_query3749
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2272_2212 :
    rowColumnCheck integerGrams directData pair2272 2212 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair2212
    2212 pair_query2212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair2212
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair2212
      64 64 56 56 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2272.permutations pair_query2212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair2212
        2272 2212 0 0 64 56 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query2212
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 56 56 64
        35 2 26 23 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query4344 ordered_query3816
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2272_2223 :
    rowColumnCheck integerGrams directData pair2272 2223 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair2223
    2223 pair_query2223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair2223
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair2223
      64 64 57 57 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2272.permutations pair_query2223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair2223
        2272 2223 0 0 64 57 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query2223
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4345 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 57 57 64
        2 1 19 9 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query4345 ordered_query3883
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0769 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2272_2233 :
    rowColumnCheck integerGrams directData pair2272 2233 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair2233
    2233 pair_query2233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair2233
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair2233
      64 64 58 58 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2272.permutations pair_query2233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair2233
        2272 2233 0 0 64 58 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query2233
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 58 58 64
        10 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4346 ordered_query3950
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2272_2242 :
    rowColumnCheck integerGrams directData pair2272 2242 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair2242
    2242 pair_query2242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair2242
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair2242
      64 64 59 59 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2272.permutations pair_query2242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair2242
        2272 2242 0 0 64 59 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query2242
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 59 59 64
        138 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4347 ordered_query4017
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2272_2250 :
    rowColumnCheck integerGrams directData pair2272 2250 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair2250
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair2250
      64 64 60 60 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2272.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair2250
        2272 2250 0 0 64 60 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 60 60 64
        130 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4348 ordered_query4084
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2272_2257 :
    rowColumnCheck integerGrams directData pair2272 2257 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair2257
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair2257
      64 64 61 61 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2272.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair2257
        2272 2257 0 0 64 61 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4349 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 61 61 64
        6 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4349 ordered_query4151
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2272_2263 :
    rowColumnCheck integerGrams directData pair2272 2263 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair2263
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair2263
      64 64 62 62 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2272.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair2263
        2272 2263 0 0 64 62 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 62 62 64
        70 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4350 ordered_query4218
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2272_2268 :
    rowColumnCheck integerGrams directData pair2272 2268 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair2268
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair2268
      64 64 63 63 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2272.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair2268
        2272 2268 0 0 64 63 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4351 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 63 63 64
        66 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4351 ordered_query4285
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2272_2272 :
    rowColumnCheck integerGrams directData pair2272 2272 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair2272
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair2272
      64 64 64 64 128695636848020381690104523970
      38362529847845864109895476030
      pair_query2272.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair2272
        2272 2272 0 0 64 64 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4352 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 64 64 64
        0 0 64 64 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query4352 ordered_query4352
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4352 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_2272_2275 :
    rowColumnCheck integerGrams directData pair2272 2275 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair2275
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair2275
      64 64 65 65 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2272.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair2275
        2272 2275 0 0 64 65 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4353 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 65 65 64
        32 1 39 29 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4353 ordered_query4419
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1589 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2272_2277 :
    rowColumnCheck integerGrams directData pair2272 2277 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair2277
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair2277
      64 64 66 66 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2272.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair2277
        2272 2277 0 0 64 66 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 66 66 64
        34 1 29 39 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4354 ordered_query4486
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1199 (by decide +kernel))
  · exact scalar065_08

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
