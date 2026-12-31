/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First063/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First063/ColumnBatches/Batch001.coefficient_2268_1717
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2268_1717 :
    rowColumnCheck integerGrams directData pair2268 1717 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair1717
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair1717
      63 63 34 34 234991000459037721666828060
      23630461384664711678333171940
      pair_query2268.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair1717
        2268 1717 0 0 63 34 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 34 34 63
        116 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4255 ordered_query2341
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2268_1750 :
    rowColumnCheck integerGrams directData pair2268 1750 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair1750
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair1750
      63 63 35 35 234991000459037721666828060
      23630461384664711678333171940
      pair_query2268.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair1750
        2268 1750 0 0 63 35 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 35 35 63
        52 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4256 ordered_query2408
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2268_1782 :
    rowColumnCheck integerGrams directData pair2268 1782 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair1782
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair1782
      63 63 36 36 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2268.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair1782
        2268 1782 0 0 63 36 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 36 36 63
        48 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4257 ordered_query2475
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2268_1813 :
    rowColumnCheck integerGrams directData pair2268 1813 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair1813
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair1813
      63 63 37 37 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2268.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair1813
        2268 1813 0 0 63 37 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 37 37 63
        81 2 25 20 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query4258 ordered_query2542
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2268_1843 :
    rowColumnCheck integerGrams directData pair2268 1843 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair1843
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair1843
      63 63 38 38 234991000459037721666828060
      23630461384664711678333171940
      pair_query2268.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair1843
        2268 1843 0 0 63 38 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 38 38 63
        89 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4259 ordered_query2609
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2268_1872 :
    rowColumnCheck integerGrams directData pair2268 1872 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair1872
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair1872
      63 63 39 39 234991000459037721666828060
      23630461384664711678333171940
      pair_query2268.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair1872
        2268 1872 0 0 63 39 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 39 39 63
        217 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4260 ordered_query2676
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2268_1900 :
    rowColumnCheck integerGrams directData pair2268 1900 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair1900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair1900
      63 63 40 40 234991000459037721666828060
      23630461384664711678333171940
      pair_query2268.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair1900
        2268 1900 0 0 63 40 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 40 40 63
        209 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4261 ordered_query2743
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2268_1927 :
    rowColumnCheck integerGrams directData pair2268 1927 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair1927
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair1927
      63 63 41 41 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2268.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair1927
        2268 1927 0 0 63 41 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4262 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 41 41 63
        85 2 27 22 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query4262 ordered_query2810
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2268_1953 :
    rowColumnCheck integerGrams directData pair2268 1953 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair1953
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair1953
      63 63 42 42 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2268.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair1953
        2268 1953 0 0 63 42 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 42 42 63
        21 2 27 22 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query4263 ordered_query2877
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2268_1978 :
    rowColumnCheck integerGrams directData pair2268 1978 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair1978
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair1978
      63 63 43 43 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2268.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair1978
        2268 1978 0 0 63 43 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 43 43 63
        17 1 36 26 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4264 ordered_query2944
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1466 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2268_2002 :
    rowColumnCheck integerGrams directData pair2268 2002 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair2002
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair2002
      63 63 44 44 234991000459037721666828060
      23630461384664711678333171940
      pair_query2268.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair2002
        2268 2002 0 0 63 44 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 44 44 63
        83 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4265 ordered_query3011
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2268_2025 :
    rowColumnCheck integerGrams directData pair2268 2025 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair2025
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair2025
      63 63 45 45 234991000459037721666828060
      23630461384664711678333171940
      pair_query2268.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair2025
        2268 2025 0 0 63 45 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 45 45 63
        115 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4266 ordered_query3078
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2268_2047 :
    rowColumnCheck integerGrams directData pair2268 2047 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair2047
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair2047
      63 63 46 46 234991000459037721666828060
      23630461384664711678333171940
      pair_query2268.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair2047
        2268 2047 0 0 63 46 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 46 46 63
        113 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4267 ordered_query3145
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2268_2068 :
    rowColumnCheck integerGrams directData pair2268 2068 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair2068
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair2068
      63 63 47 47 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2268.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair2068
        2268 2068 0 0 63 47 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 47 47 63
        65 2 25 20 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query4268 ordered_query3212
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2268_2088 :
    rowColumnCheck integerGrams directData pair2268 2088 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair2088
    2088 pair_query2088.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair2088
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair2088
      63 63 48 48 234991000459037721666828060
      23630461384664711678333171940
      pair_query2268.permutations pair_query2088.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair2088
        2268 2088 0 0 63 48 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query2088
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4269 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 48 48 63
        73 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4269 ordered_query3279
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2268_2107 :
    rowColumnCheck integerGrams directData pair2268 2107 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair2107
    2107 pair_query2107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair2107
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair2107
      63 63 49 49 234991000459037721666828060
      23630461384664711678333171940
      pair_query2268.permutations pair_query2107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair2107
        2268 2107 0 0 63 49 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query2107
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 49 49 63
        201 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4270 ordered_query3346
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2268_2125 :
    rowColumnCheck integerGrams directData pair2268 2125 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair2125
    2125 pair_query2125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair2125
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair2125
      63 63 50 50 234991000459037721666828060
      23630461384664711678333171940
      pair_query2268.permutations pair_query2125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair2125
        2268 2125 0 0 63 50 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query2125
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 50 50 63
        193 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4271 ordered_query3413
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2268_2142 :
    rowColumnCheck integerGrams directData pair2268 2142 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair2142
    2142 pair_query2142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair2142
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair2142
      63 63 51 51 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2268.permutations pair_query2142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair2142
        2268 2142 0 0 63 51 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query2142
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 51 51 63
        69 2 27 22 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query4272 ordered_query3480
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2268_2158 :
    rowColumnCheck integerGrams directData pair2268 2158 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair2158
    2158 pair_query2158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair2158
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair2158
      63 63 52 52 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2268.permutations pair_query2158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair2158
        2268 2158 0 0 63 52 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query2158
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 52 52 63
        5 2 27 22 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query4273 ordered_query3547
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2268_2173 :
    rowColumnCheck integerGrams directData pair2268 2173 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair2173
    2173 pair_query2173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair2173
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair2173
      63 63 53 53 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2268.permutations pair_query2173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair2173
        2268 2173 0 0 63 53 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query2173
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 53 53 63
        1 1 36 26 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4274 ordered_query3614
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1466 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2268_2187 :
    rowColumnCheck integerGrams directData pair2268 2187 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair2187
    2187 pair_query2187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair2187
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair2187
      63 63 54 54 234991000459037721666828060
      23630461384664711678333171940
      pair_query2268.permutations pair_query2187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair2187
        2268 2187 0 0 63 54 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query2187
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 54 54 63
        67 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4275 ordered_query3681
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2268_2200 :
    rowColumnCheck integerGrams directData pair2268 2200 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair2200
    2200 pair_query2200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair2200
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair2200
      63 63 55 55 234991000459037721666828060
      23630461384664711678333171940
      pair_query2268.permutations pair_query2200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair2200
        2268 2200 0 0 63 55 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query2200
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 55 55 63
        99 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4276 ordered_query3748
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2268_2212 :
    rowColumnCheck integerGrams directData pair2268 2212 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair2212
    2212 pair_query2212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair2212
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair2212
      63 63 56 56 234991000459037721666828060
      23630461384664711678333171940
      pair_query2268.permutations pair_query2212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair2212
        2268 2212 0 0 63 56 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query2212
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 56 56 63
        97 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4277 ordered_query3815
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2268_2223 :
    rowColumnCheck integerGrams directData pair2268 2223 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair2223
    2223 pair_query2223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair2223
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair2223
      63 63 57 57 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2268.permutations pair_query2223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair2223
        2268 2223 0 0 63 57 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query2223
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 57 57 63
        64 1 19 9 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query4278 ordered_query3882
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0769 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2268_2233 :
    rowColumnCheck integerGrams directData pair2268 2233 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair2233
    2233 pair_query2233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair2233
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair2233
      63 63 58 58 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2268.permutations pair_query2233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair2233
        2268 2233 0 0 63 58 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query2233
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 58 58 63
        72 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4279 ordered_query3949
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2268_2242 :
    rowColumnCheck integerGrams directData pair2268 2242 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair2242
    2242 pair_query2242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair2242
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair2242
      63 63 59 59 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2268.permutations pair_query2242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair2242
        2268 2242 0 0 63 59 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query2242
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 59 59 63
        200 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4280 ordered_query4016
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2268_2250 :
    rowColumnCheck integerGrams directData pair2268 2250 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair2250
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair2250
      63 63 60 60 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2268.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair2250
        2268 2250 0 0 63 60 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 60 60 63
        192 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4281 ordered_query4083
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2268_2257 :
    rowColumnCheck integerGrams directData pair2268 2257 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair2257
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair2257
      63 63 61 61 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2268.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair2257
        2268 2257 0 0 63 61 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 61 61 63
        68 1 39 29 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4282 ordered_query4150
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1589 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2268_2263 :
    rowColumnCheck integerGrams directData pair2268 2263 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair2263
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair2263
      63 63 62 62 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2268.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair2263
        2268 2263 0 0 63 62 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 62 62 63
        4 1 39 29 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4283 ordered_query4217
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1589 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2268_2268 :
    rowColumnCheck integerGrams directData pair2268 2268 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair2268
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair2268
      63 63 63 63 128695636848020381690104523970
      38362529847845864109895476030
      pair_query2268.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair2268
        2268 2268 0 0 63 63 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 63 63 63
        0 0 63 63 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query4284 ordered_query4284
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4284 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_2268_2272 :
    rowColumnCheck integerGrams directData pair2268 2272 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair2272
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair2272
      63 63 64 64 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2268.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair2272
        2268 2272 0 0 63 64 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 64 64 63
        66 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4285 ordered_query4351
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2268_2275 :
    rowColumnCheck integerGrams directData pair2268 2275 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair2275
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair2275
      63 63 65 65 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2268.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair2275
        2268 2275 0 0 63 65 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 65 65 63
        98 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4286 ordered_query4418
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2268_2277 :
    rowColumnCheck integerGrams directData pair2268 2277 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair2277
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair2277
      63 63 66 66 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2268.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair2277
        2268 2277 0 0 63 66 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 66 66 63
        96 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4287 ordered_query4485
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
