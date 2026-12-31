/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First062/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First062/ColumnBatches/Batch001.coefficient_2263_1717
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2263_1717 :
    rowColumnCheck integerGrams directData pair2263 1717 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1717
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1717
      62 62 34 34 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1717
        2263 1717 0 0 62 34 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 34 34 62
        112 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4188 ordered_query2340
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_1750 :
    rowColumnCheck integerGrams directData pair2263 1750 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1750
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1750
      62 62 35 35 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2263.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1750
        2263 1750 0 0 62 35 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 35 35 62
        48 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4189 ordered_query2407
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2263_1782 :
    rowColumnCheck integerGrams directData pair2263 1782 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1782
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1782
      62 62 36 36 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1782
        2263 1782 0 0 62 36 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 36 36 62
        52 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4190 ordered_query2474
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_1813 :
    rowColumnCheck integerGrams directData pair2263 1813 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1813
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1813
      62 62 37 37 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2263.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1813
        2263 1813 0 0 62 37 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 37 37 62
        85 2 25 20 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query4191 ordered_query2541
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2263_1843 :
    rowColumnCheck integerGrams directData pair2263 1843 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1843
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1843
      62 62 38 38 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1843
        2263 1843 0 0 62 38 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 38 38 62
        93 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4192 ordered_query2608
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_1872 :
    rowColumnCheck integerGrams directData pair2263 1872 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1872
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1872
      62 62 39 39 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1872
        2263 1872 0 0 62 39 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 39 39 62
        221 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4193 ordered_query2675
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_1900 :
    rowColumnCheck integerGrams directData pair2263 1900 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1900
      62 62 40 40 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1900
        2263 1900 0 0 62 40 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 40 40 62
        213 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4194 ordered_query2742
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_1927 :
    rowColumnCheck integerGrams directData pair2263 1927 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1927
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1927
      62 62 41 41 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2263.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1927
        2263 1927 0 0 62 41 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 41 41 62
        81 2 26 23 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query4195 ordered_query2809
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2263_1953 :
    rowColumnCheck integerGrams directData pair2263 1953 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1953
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1953
      62 62 42 42 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2263.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1953
        2263 1953 0 0 62 42 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 42 42 62
        17 1 35 25 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4196 ordered_query2876
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1425 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2263_1978 :
    rowColumnCheck integerGrams directData pair2263 1978 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1978
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1978
      62 62 43 43 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2263.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1978
        2263 1978 0 0 62 43 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 43 43 62
        21 2 26 23 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query4197 ordered_query2943
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2263_2002 :
    rowColumnCheck integerGrams directData pair2263 2002 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2002
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2002
      62 62 44 44 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2002
        2263 2002 0 0 62 44 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4198 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 44 44 62
        87 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4198 ordered_query3010
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_2025 :
    rowColumnCheck integerGrams directData pair2263 2025 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2025
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2025
      62 62 45 45 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2025
        2263 2025 0 0 62 45 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 45 45 62
        119 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4199 ordered_query3077
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_2047 :
    rowColumnCheck integerGrams directData pair2263 2047 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2047
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2047
      62 62 46 46 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2047
        2263 2047 0 0 62 46 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 46 46 62
        117 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4200 ordered_query3144
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_2068 :
    rowColumnCheck integerGrams directData pair2263 2068 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2068
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2068
      62 62 47 47 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2263.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2068
        2263 2068 0 0 62 47 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 47 47 62
        69 2 25 20 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query4201 ordered_query3211
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2263_2088 :
    rowColumnCheck integerGrams directData pair2263 2088 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2088
    2088 pair_query2088.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2088
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2088
      62 62 48 48 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query2088.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2088
        2263 2088 0 0 62 48 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2088
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 48 48 62
        77 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4202 ordered_query3278
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_2107 :
    rowColumnCheck integerGrams directData pair2263 2107 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2107
    2107 pair_query2107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2107
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2107
      62 62 49 49 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query2107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2107
        2263 2107 0 0 62 49 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2107
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 49 49 62
        205 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4203 ordered_query3345
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_2125 :
    rowColumnCheck integerGrams directData pair2263 2125 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2125
    2125 pair_query2125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2125
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2125
      62 62 50 50 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query2125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2125
        2263 2125 0 0 62 50 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2125
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 50 50 62
        197 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4204 ordered_query3412
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_2142 :
    rowColumnCheck integerGrams directData pair2263 2142 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2142
    2142 pair_query2142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2142
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2142
      62 62 51 51 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2263.permutations pair_query2142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2142
        2263 2142 0 0 62 51 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2142
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 51 51 62
        65 2 26 23 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query4205 ordered_query3479
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2263_2158 :
    rowColumnCheck integerGrams directData pair2263 2158 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2158
    2158 pair_query2158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2158
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2158
      62 62 52 52 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2263.permutations pair_query2158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2158
        2263 2158 0 0 62 52 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2158
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 52 52 62
        1 1 35 25 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4206 ordered_query3546
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1425 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2263_2173 :
    rowColumnCheck integerGrams directData pair2263 2173 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2173
    2173 pair_query2173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2173
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2173
      62 62 53 53 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2263.permutations pair_query2173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2173
        2263 2173 0 0 62 53 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2173
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 53 53 62
        5 2 26 23 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query4207 ordered_query3613
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2263_2187 :
    rowColumnCheck integerGrams directData pair2263 2187 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2187
    2187 pair_query2187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2187
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2187
      62 62 54 54 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query2187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2187
        2263 2187 0 0 62 54 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2187
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 54 54 62
        71 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4208 ordered_query3680
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_2200 :
    rowColumnCheck integerGrams directData pair2263 2200 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2200
    2200 pair_query2200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2200
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2200
      62 62 55 55 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query2200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2200
        2263 2200 0 0 62 55 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2200
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 55 55 62
        103 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4209 ordered_query3747
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_2212 :
    rowColumnCheck integerGrams directData pair2263 2212 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2212
    2212 pair_query2212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2212
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2212
      62 62 56 56 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query2212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2212
        2263 2212 0 0 62 56 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2212
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 56 56 62
        101 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4210 ordered_query3814
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_2223 :
    rowColumnCheck integerGrams directData pair2263 2223 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2223
    2223 pair_query2223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2223
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2223
      62 62 57 57 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2263.permutations pair_query2223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2223
        2263 2223 0 0 62 57 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2223
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 57 57 62
        68 1 19 9 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query4211 ordered_query3881
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0769 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2263_2233 :
    rowColumnCheck integerGrams directData pair2263 2233 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2233
    2233 pair_query2233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2233
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2233
      62 62 58 58 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2263.permutations pair_query2233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2233
        2263 2233 0 0 62 58 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2233
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 58 58 62
        76 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4212 ordered_query3948
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2263_2242 :
    rowColumnCheck integerGrams directData pair2263 2242 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2242
    2242 pair_query2242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2242
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2242
      62 62 59 59 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2263.permutations pair_query2242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2242
        2263 2242 0 0 62 59 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2242
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 59 59 62
        204 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4213 ordered_query4015
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2263_2250 :
    rowColumnCheck integerGrams directData pair2263 2250 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2250
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2250
      62 62 60 60 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2263.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2250
        2263 2250 0 0 62 60 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 60 60 62
        196 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4214 ordered_query4082
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2263_2257 :
    rowColumnCheck integerGrams directData pair2263 2257 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2257
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2257
      62 62 61 61 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2263.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2257
        2263 2257 0 0 62 61 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 61 61 62
        64 1 29 39 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4215 ordered_query4149
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1199 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2263_2263 :
    rowColumnCheck integerGrams directData pair2263 2263 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2263
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2263
      62 62 62 62 128695636848020381690104523970
      38362529847845864109895476030
      pair_query2263.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2263
        2263 2263 0 0 62 62 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 62 62
        0 0 62 62 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query4216 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4216 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_2263_2268 :
    rowColumnCheck integerGrams directData pair2263 2268 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2268
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2268
      62 62 63 63 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2263.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2268
        2263 2268 0 0 62 63 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 63 63 62
        4 1 29 39 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4217 ordered_query4283
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1199 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2263_2272 :
    rowColumnCheck integerGrams directData pair2263 2272 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2272
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2272
      62 62 64 64 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2263.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2272
        2263 2272 0 0 62 64 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 64 64 62
        70 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4218 ordered_query4350
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2263_2275 :
    rowColumnCheck integerGrams directData pair2263 2275 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2275
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2275
      62 62 65 65 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2263.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2275
        2263 2275 0 0 62 65 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 65 65 62
        102 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4219 ordered_query4417
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2263_2277 :
    rowColumnCheck integerGrams directData pair2263 2277 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2277
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2277
      62 62 66 66 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2263.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2277
        2263 2277 0 0 62 66 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4220 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 66 66 62
        100 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4220 ordered_query4484
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
