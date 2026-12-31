/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First055/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First055/ColumnBatches/Batch001.coefficient_2200_1717
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2200_1717 :
    rowColumnCheck integerGrams directData pair2200 1717 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair1717
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair1717
      55 55 34 34 234991000459037721666828060
      23630461384664711678333171940
      pair_query2200.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair1717
        2200 1717 0 0 55 34 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3719 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 34 34 55
        23 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3719 ordered_query2333
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2200_1750 :
    rowColumnCheck integerGrams directData pair2200 1750 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair1750
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair1750
      55 55 35 35 234991000459037721666828060
      23630461384664711678333171940
      pair_query2200.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair1750
        2200 1750 0 0 55 35 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3720 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 35 35 55
        87 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3720 ordered_query2400
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2200_1782 :
    rowColumnCheck integerGrams directData pair2200 1782 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair1782
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair1782
      55 55 36 36 234991000459037721666828060
      23630461384664711678333171940
      pair_query2200.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair1782
        2200 1782 0 0 55 36 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3721 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 36 36 55
        83 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3721 ordered_query2467
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2200_1813 :
    rowColumnCheck integerGrams directData pair2200 1813 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair1813
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair1813
      55 55 37 37 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2200.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair1813
        2200 1813 0 0 55 37 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3722 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 37 37 55
        50 2 21 24 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3722 ordered_query2534
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2200_1843 :
    rowColumnCheck integerGrams directData pair2200 1843 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair1843
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair1843
      55 55 38 38 234991000459037721666828060
      23630461384664711678333171940
      pair_query2200.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair1843
        2200 1843 0 0 55 38 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 38 38 55
        58 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3723 ordered_query2601
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2200_1872 :
    rowColumnCheck integerGrams directData pair2200 1872 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair1872
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair1872
      55 55 39 39 234991000459037721666828060
      23630461384664711678333171940
      pair_query2200.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair1872
        2200 1872 0 0 55 39 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3724 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 39 39 55
        186 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3724 ordered_query2668
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2200_1900 :
    rowColumnCheck integerGrams directData pair2200 1900 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair1900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair1900
      55 55 40 40 234991000459037721666828060
      23630461384664711678333171940
      pair_query2200.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair1900
        2200 1900 0 0 55 40 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 40 40 55
        178 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3725 ordered_query2735
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2200_1927 :
    rowColumnCheck integerGrams directData pair2200 1927 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair1927
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair1927
      55 55 41 41 234991000459037721666828060
      23630461384664711678333171940
      pair_query2200.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair1927
        2200 1927 0 0 55 41 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3726 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 41 41 55
        54 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3726 ordered_query2802
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2200_1953 :
    rowColumnCheck integerGrams directData pair2200 1953 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair1953
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair1953
      55 55 42 42 234991000459037721666828060
      23630461384664711678333171940
      pair_query2200.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair1953
        2200 1953 0 0 55 42 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3727 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 42 42 55
        118 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3727 ordered_query2869
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2200_1978 :
    rowColumnCheck integerGrams directData pair2200 1978 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair1978
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair1978
      55 55 43 43 234991000459037721666828060
      23630461384664711678333171940
      pair_query2200.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair1978
        2200 1978 0 0 55 43 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3728 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 43 43 55
        114 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3728 ordered_query2936
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2200_2002 :
    rowColumnCheck integerGrams directData pair2200 2002 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair2002
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair2002
      55 55 44 44 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2200.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair2002
        2200 2002 0 0 55 44 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3729 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 44 44 55
        48 2 22 27 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3729 ordered_query3003
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2200_2025 :
    rowColumnCheck integerGrams directData pair2200 2025 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair2025
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair2025
      55 55 45 45 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2200.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair2025
        2200 2025 0 0 55 45 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3730 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 45 45 55
        16 1 28 38 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3730 ordered_query3070
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1158 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2200_2047 :
    rowColumnCheck integerGrams directData pair2200 2047 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair2047
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair2047
      55 55 46 46 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2200.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair2047
        2200 2047 0 0 55 46 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3731 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 46 46 55
        18 2 22 27 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3731 ordered_query3137
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2200_2068 :
    rowColumnCheck integerGrams directData pair2200 2068 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair2068
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair2068
      55 55 47 47 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2200.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair2068
        2200 2068 0 0 55 47 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3732 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 47 47 55
        34 1 18 8 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3732 ordered_query3204
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0728 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2200_2088 :
    rowColumnCheck integerGrams directData pair2200 2088 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair2088
    2088 pair_query2088.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair2088
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair2088
      55 55 48 48 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2200.permutations pair_query2088.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair2088
        2200 2088 0 0 55 48 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query2088
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3733 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 48 48 55
        42 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3733 ordered_query3271
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2200_2107 :
    rowColumnCheck integerGrams directData pair2200 2107 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair2107
    2107 pair_query2107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair2107
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair2107
      55 55 49 49 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2200.permutations pair_query2107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair2107
        2200 2107 0 0 55 49 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query2107
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3734 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 49 49 55
        170 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3734 ordered_query3338
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2200_2125 :
    rowColumnCheck integerGrams directData pair2200 2125 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair2125
    2125 pair_query2125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair2125
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair2125
      55 55 50 50 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2200.permutations pair_query2125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair2125
        2200 2125 0 0 55 50 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query2125
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3735 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 50 50 55
        162 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3735 ordered_query3405
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2200_2142 :
    rowColumnCheck integerGrams directData pair2200 2142 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair2142
    2142 pair_query2142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair2142
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair2142
      55 55 51 51 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2200.permutations pair_query2142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair2142
        2200 2142 0 0 55 51 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query2142
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3736 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 51 51 55
        38 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3736 ordered_query3472
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2200_2158 :
    rowColumnCheck integerGrams directData pair2200 2158 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair2158
    2158 pair_query2158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair2158
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair2158
      55 55 52 52 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2200.permutations pair_query2158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair2158
        2200 2158 0 0 55 52 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query2158
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3737 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 52 52 55
        102 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3737 ordered_query3539
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2200_2173 :
    rowColumnCheck integerGrams directData pair2200 2173 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair2173
    2173 pair_query2173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair2173
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair2173
      55 55 53 53 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2200.permutations pair_query2173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair2173
        2200 2173 0 0 55 53 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query2173
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 53 53 55
        98 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3738 ordered_query3606
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2200_2187 :
    rowColumnCheck integerGrams directData pair2200 2187 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair2187
    2187 pair_query2187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair2187
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair2187
      55 55 54 54 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2200.permutations pair_query2187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair2187
        2200 2187 0 0 55 54 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query2187
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3739 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 54 54 55
        32 1 28 38 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3739 ordered_query3673
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1158 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2200_2200 :
    rowColumnCheck integerGrams directData pair2200 2200 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair2200
    2200 pair_query2200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair2200
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair2200
      55 55 55 55 128695636848020381690104523970
      38362529847845864109895476030
      pair_query2200.permutations pair_query2200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair2200
        2200 2200 0 0 55 55 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query2200
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3740 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 55 55 55
        0 0 55 55 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query3740 ordered_query3740
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3740 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_2200_2212 :
    rowColumnCheck integerGrams directData pair2200 2212 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair2212
    2212 pair_query2212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair2212
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair2212
      55 55 56 56 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2200.permutations pair_query2212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair2212
        2200 2212 0 0 55 56 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query2212
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3741 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 56 56 55
        2 1 28 38 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3741 ordered_query3807
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1158 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2200_2223 :
    rowColumnCheck integerGrams directData pair2200 2223 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair2223
    2223 pair_query2223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair2223
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair2223
      55 55 57 57 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2200.permutations pair_query2223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair2223
        2200 2223 0 0 55 57 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query2223
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3742 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 57 57 55
        35 2 21 24 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3742 ordered_query3874
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2200_2233 :
    rowColumnCheck integerGrams directData pair2200 2233 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair2233
    2233 pair_query2233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair2233
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair2233
      55 55 58 58 234991000459037721666828060
      23630461384664711678333171940
      pair_query2200.permutations pair_query2233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair2233
        2200 2233 0 0 55 58 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query2233
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3743 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 58 58 55
        43 3 15 16 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3743 ordered_query3941
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2200_2242 :
    rowColumnCheck integerGrams directData pair2200 2242 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair2242
    2242 pair_query2242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair2242
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair2242
      55 55 59 59 234991000459037721666828060
      23630461384664711678333171940
      pair_query2200.permutations pair_query2242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair2242
        2200 2242 0 0 55 59 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query2242
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3744 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 59 59 55
        171 3 15 16 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3744 ordered_query4008
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2200_2250 :
    rowColumnCheck integerGrams directData pair2200 2250 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair2250
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair2250
      55 55 60 60 234991000459037721666828060
      23630461384664711678333171940
      pair_query2200.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair2250
        2200 2250 0 0 55 60 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3745 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 60 60 55
        163 3 15 16 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3745 ordered_query4075
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2200_2257 :
    rowColumnCheck integerGrams directData pair2200 2257 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair2257
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair2257
      55 55 61 61 234991000459037721666828060
      23630461384664711678333171940
      pair_query2200.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair2257
        2200 2257 0 0 55 61 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3746 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 61 61 55
        39 3 15 16 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3746 ordered_query4142
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2200_2263 :
    rowColumnCheck integerGrams directData pair2200 2263 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair2263
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair2263
      55 55 62 62 234991000459037721666828060
      23630461384664711678333171940
      pair_query2200.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair2263
        2200 2263 0 0 55 62 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 62 62 55
        103 3 15 16 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3747 ordered_query4209
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2200_2268 :
    rowColumnCheck integerGrams directData pair2200 2268 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair2268
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair2268
      55 55 63 63 234991000459037721666828060
      23630461384664711678333171940
      pair_query2200.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair2268
        2200 2268 0 0 55 63 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 63 63 55
        99 3 15 16 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3748 ordered_query4276
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2200_2272 :
    rowColumnCheck integerGrams directData pair2200 2272 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair2272
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair2272
      55 55 64 64 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2200.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair2272
        2200 2272 0 0 55 64 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3749 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 64 64 55
        33 2 22 27 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3749 ordered_query4343
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2200_2275 :
    rowColumnCheck integerGrams directData pair2200 2275 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair2275
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair2275
      55 55 65 65 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2200.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair2275
        2200 2275 0 0 55 65 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 65 65 55
        1 1 28 38 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3750 ordered_query4410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1158 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2200_2277 :
    rowColumnCheck integerGrams directData pair2200 2277 = true := by
  apply row_decoded_column integerGrams directData pair2200 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2200 pair2277
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2200 pair2277
      55 55 66 66 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2200.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2200 pair2277
        2200 2277 0 0 55 66 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2200 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3751 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 66 66 55
        3 2 22 27 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3751 ordered_query4477
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
