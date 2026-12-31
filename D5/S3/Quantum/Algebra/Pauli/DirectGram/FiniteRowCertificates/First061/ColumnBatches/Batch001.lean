/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First061/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First061/ColumnBatches/Batch001.coefficient_2257_1717
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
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

theorem coefficient_2257_1717 :
    rowColumnCheck integerGrams directData pair2257 1717 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair1717
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair1717
      61 61 34 34 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2257.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair1717
        2257 1717 0 0 61 34 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 34 34 61
        48 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4121 ordered_query2339
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2257_1750 :
    rowColumnCheck integerGrams directData pair2257 1750 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair1750
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair1750
      61 61 35 35 234991000459037721666828060
      23630461384664711678333171940
      pair_query2257.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair1750
        2257 1750 0 0 61 35 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 35 35 61
        112 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4122 ordered_query2406
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2257_1782 :
    rowColumnCheck integerGrams directData pair2257 1782 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair1782
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair1782
      61 61 36 36 234991000459037721666828060
      23630461384664711678333171940
      pair_query2257.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair1782
        2257 1782 0 0 61 36 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 36 36 61
        116 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4123 ordered_query2473
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2257_1813 :
    rowColumnCheck integerGrams directData pair2257 1813 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair1813
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair1813
      61 61 37 37 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2257.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair1813
        2257 1813 0 0 61 37 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 37 37 61
        21 2 25 20 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query4124 ordered_query2540
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2257_1843 :
    rowColumnCheck integerGrams directData pair2257 1843 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair1843
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair1843
      61 61 38 38 234991000459037721666828060
      23630461384664711678333171940
      pair_query2257.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair1843
        2257 1843 0 0 61 38 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 38 38 61
        29 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4125 ordered_query2607
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2257_1872 :
    rowColumnCheck integerGrams directData pair2257 1872 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair1872
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair1872
      61 61 39 39 234991000459037721666828060
      23630461384664711678333171940
      pair_query2257.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair1872
        2257 1872 0 0 61 39 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 39 39 61
        157 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4126 ordered_query2674
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2257_1900 :
    rowColumnCheck integerGrams directData pair2257 1900 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair1900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair1900
      61 61 40 40 234991000459037721666828060
      23630461384664711678333171940
      pair_query2257.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair1900
        2257 1900 0 0 61 40 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 40 40 61
        149 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4127 ordered_query2741
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2257_1927 :
    rowColumnCheck integerGrams directData pair2257 1927 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair1927
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair1927
      61 61 41 41 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2257.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair1927
        2257 1927 0 0 61 41 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 41 41 61
        17 1 34 24 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4128 ordered_query2808
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1384 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2257_1953 :
    rowColumnCheck integerGrams directData pair2257 1953 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair1953
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair1953
      61 61 42 42 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2257.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair1953
        2257 1953 0 0 61 42 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 42 42 61
        81 2 27 22 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query4129 ordered_query2875
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2257_1978 :
    rowColumnCheck integerGrams directData pair2257 1978 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair1978
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair1978
      61 61 43 43 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2257.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair1978
        2257 1978 0 0 61 43 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 43 43 61
        85 2 26 23 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query4130 ordered_query2942
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2257_2002 :
    rowColumnCheck integerGrams directData pair2257 2002 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair2002
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair2002
      61 61 44 44 234991000459037721666828060
      23630461384664711678333171940
      pair_query2257.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair2002
        2257 2002 0 0 61 44 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 44 44 61
        23 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4131 ordered_query3009
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2257_2025 :
    rowColumnCheck integerGrams directData pair2257 2025 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair2025
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair2025
      61 61 45 45 234991000459037721666828060
      23630461384664711678333171940
      pair_query2257.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair2025
        2257 2025 0 0 61 45 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 45 45 61
        55 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4132 ordered_query3076
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2257_2047 :
    rowColumnCheck integerGrams directData pair2257 2047 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair2047
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair2047
      61 61 46 46 234991000459037721666828060
      23630461384664711678333171940
      pair_query2257.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair2047
        2257 2047 0 0 61 46 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 46 46 61
        53 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4133 ordered_query3143
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2257_2068 :
    rowColumnCheck integerGrams directData pair2257 2068 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair2068
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair2068
      61 61 47 47 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2257.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair2068
        2257 2068 0 0 61 47 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 47 47 61
        5 2 25 20 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query4134 ordered_query3210
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2257_2088 :
    rowColumnCheck integerGrams directData pair2257 2088 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair2088
    2088 pair_query2088.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair2088
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair2088
      61 61 48 48 234991000459037721666828060
      23630461384664711678333171940
      pair_query2257.permutations pair_query2088.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair2088
        2257 2088 0 0 61 48 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query2088
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 48 48 61
        13 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4135 ordered_query3277
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2257_2107 :
    rowColumnCheck integerGrams directData pair2257 2107 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair2107
    2107 pair_query2107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair2107
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair2107
      61 61 49 49 234991000459037721666828060
      23630461384664711678333171940
      pair_query2257.permutations pair_query2107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair2107
        2257 2107 0 0 61 49 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query2107
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 49 49 61
        141 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4136 ordered_query3344
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2257_2125 :
    rowColumnCheck integerGrams directData pair2257 2125 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair2125
    2125 pair_query2125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair2125
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair2125
      61 61 50 50 234991000459037721666828060
      23630461384664711678333171940
      pair_query2257.permutations pair_query2125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair2125
        2257 2125 0 0 61 50 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query2125
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 50 50 61
        133 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4137 ordered_query3411
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2257_2142 :
    rowColumnCheck integerGrams directData pair2257 2142 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair2142
    2142 pair_query2142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair2142
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair2142
      61 61 51 51 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2257.permutations pair_query2142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair2142
        2257 2142 0 0 61 51 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query2142
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 51 51 61
        1 1 34 24 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4138 ordered_query3478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1384 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2257_2158 :
    rowColumnCheck integerGrams directData pair2257 2158 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair2158
    2158 pair_query2158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair2158
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair2158
      61 61 52 52 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2257.permutations pair_query2158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair2158
        2257 2158 0 0 61 52 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query2158
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 52 52 61
        65 2 27 22 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query4139 ordered_query3545
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2257_2173 :
    rowColumnCheck integerGrams directData pair2257 2173 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair2173
    2173 pair_query2173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair2173
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair2173
      61 61 53 53 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2257.permutations pair_query2173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair2173
        2257 2173 0 0 61 53 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query2173
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 53 53 61
        69 2 26 23 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query4140 ordered_query3612
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2257_2187 :
    rowColumnCheck integerGrams directData pair2257 2187 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair2187
    2187 pair_query2187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair2187
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair2187
      61 61 54 54 234991000459037721666828060
      23630461384664711678333171940
      pair_query2257.permutations pair_query2187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair2187
        2257 2187 0 0 61 54 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query2187
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 54 54 61
        7 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4141 ordered_query3679
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2257_2200 :
    rowColumnCheck integerGrams directData pair2257 2200 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair2200
    2200 pair_query2200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair2200
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair2200
      61 61 55 55 234991000459037721666828060
      23630461384664711678333171940
      pair_query2257.permutations pair_query2200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair2200
        2257 2200 0 0 61 55 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query2200
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 55 55 61
        39 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4142 ordered_query3746
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2257_2212 :
    rowColumnCheck integerGrams directData pair2257 2212 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair2212
    2212 pair_query2212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair2212
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair2212
      61 61 56 56 234991000459037721666828060
      23630461384664711678333171940
      pair_query2257.permutations pair_query2212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair2212
        2257 2212 0 0 61 56 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query2212
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 56 56 61
        37 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4143 ordered_query3813
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2257_2223 :
    rowColumnCheck integerGrams directData pair2257 2223 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair2223
    2223 pair_query2223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair2223
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair2223
      61 61 57 57 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2257.permutations pair_query2223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair2223
        2257 2223 0 0 61 57 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query2223
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 57 57 61
        4 1 19 9 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query4144 ordered_query3880
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0769 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2257_2233 :
    rowColumnCheck integerGrams directData pair2257 2233 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair2233
    2233 pair_query2233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair2233
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair2233
      61 61 58 58 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2257.permutations pair_query2233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair2233
        2257 2233 0 0 61 58 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query2233
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 58 58 61
        12 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4145 ordered_query3947
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2257_2242 :
    rowColumnCheck integerGrams directData pair2257 2242 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair2242
    2242 pair_query2242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair2242
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair2242
      61 61 59 59 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2257.permutations pair_query2242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair2242
        2257 2242 0 0 61 59 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query2242
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 59 59 61
        140 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4146 ordered_query4014
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2257_2250 :
    rowColumnCheck integerGrams directData pair2257 2250 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair2250
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair2250
      61 61 60 60 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2257.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair2250
        2257 2250 0 0 61 60 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 60 60 61
        132 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4147 ordered_query4081
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2257_2257 :
    rowColumnCheck integerGrams directData pair2257 2257 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair2257
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair2257
      61 61 61 61 128695636848020381690104523970
      38362529847845864109895476030
      pair_query2257.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair2257
        2257 2257 0 0 61 61 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 61 61
        0 0 61 61 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query4148 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4148 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_2257_2263 :
    rowColumnCheck integerGrams directData pair2257 2263 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair2263
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair2263
      61 61 62 62 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2257.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair2263
        2257 2263 0 0 61 62 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 62 62 61
        64 1 39 29 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4149 ordered_query4215
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1589 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2257_2268 :
    rowColumnCheck integerGrams directData pair2257 2268 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair2268
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair2268
      61 61 63 63 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2257.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair2268
        2257 2268 0 0 61 63 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 63 63 61
        68 1 29 39 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4150 ordered_query4282
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1199 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2257_2272 :
    rowColumnCheck integerGrams directData pair2257 2272 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair2272
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair2272
      61 61 64 64 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2257.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair2272
        2257 2272 0 0 61 64 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 64 64 61
        6 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4151 ordered_query4349
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2257_2275 :
    rowColumnCheck integerGrams directData pair2257 2275 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair2275
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair2275
      61 61 65 65 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2257.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair2275
        2257 2275 0 0 61 65 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 65 65 61
        38 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4152 ordered_query4416
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2257_2277 :
    rowColumnCheck integerGrams directData pair2257 2277 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair2277
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair2277
      61 61 66 66 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2257.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair2277
        2257 2277 0 0 61 66 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 66 66 61
        36 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4153 ordered_query4483
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
