/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First056/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First056/ColumnBatches/Batch001.coefficient_2212_1717
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2212_1717 :
    rowColumnCheck integerGrams directData pair2212 1717 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair1717
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair1717
      56 56 34 34 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2212.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair1717
        2212 1717 0 0 56 34 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3786 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 34 34 56
        21 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3786 ordered_query2334
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2212_1750 :
    rowColumnCheck integerGrams directData pair2212 1750 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair1750
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair1750
      56 56 35 35 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2212.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair1750
        2212 1750 0 0 56 35 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3787 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 35 35 56
        85 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3787 ordered_query2401
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2212_1782 :
    rowColumnCheck integerGrams directData pair2212 1782 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair1782
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair1782
      56 56 36 36 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2212.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair1782
        2212 1782 0 0 56 36 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3788 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 36 36 56
        81 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3788 ordered_query2468
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2212_1813 :
    rowColumnCheck integerGrams directData pair2212 1813 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair1813
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair1813
      56 56 37 37 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2212.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair1813
        2212 1813 0 0 56 37 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3789 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 37 37 56
        48 2 21 24 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3789 ordered_query2535
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2212_1843 :
    rowColumnCheck integerGrams directData pair2212 1843 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair1843
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair1843
      56 56 38 38 234991000459037721666828060
      23630461384664711678333171940
      pair_query2212.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair1843
        2212 1843 0 0 56 38 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3790 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 38 38 56
        56 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3790 ordered_query2602
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2212_1872 :
    rowColumnCheck integerGrams directData pair2212 1872 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair1872
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair1872
      56 56 39 39 234991000459037721666828060
      23630461384664711678333171940
      pair_query2212.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair1872
        2212 1872 0 0 56 39 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3791 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 39 39 56
        184 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3791 ordered_query2669
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2212_1900 :
    rowColumnCheck integerGrams directData pair2212 1900 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair1900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair1900
      56 56 40 40 234991000459037721666828060
      23630461384664711678333171940
      pair_query2212.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair1900
        2212 1900 0 0 56 40 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3792 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 40 40 56
        176 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3792 ordered_query2736
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2212_1927 :
    rowColumnCheck integerGrams directData pair2212 1927 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair1927
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair1927
      56 56 41 41 234991000459037721666828060
      23630461384664711678333171940
      pair_query2212.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair1927
        2212 1927 0 0 56 41 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3793 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 41 41 56
        52 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3793 ordered_query2803
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2212_1953 :
    rowColumnCheck integerGrams directData pair2212 1953 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair1953
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair1953
      56 56 42 42 234991000459037721666828060
      23630461384664711678333171940
      pair_query2212.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair1953
        2212 1953 0 0 56 42 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3794 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 42 42 56
        116 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3794 ordered_query2870
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2212_1978 :
    rowColumnCheck integerGrams directData pair2212 1978 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair1978
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair1978
      56 56 43 43 234991000459037721666828060
      23630461384664711678333171940
      pair_query2212.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair1978
        2212 1978 0 0 56 43 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3795 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 43 43 56
        112 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3795 ordered_query2937
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2212_2002 :
    rowColumnCheck integerGrams directData pair2212 2002 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair2002
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair2002
      56 56 44 44 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2212.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair2002
        2212 2002 0 0 56 44 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3796 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 44 44 56
        50 2 23 26 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3796 ordered_query3004
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2212_2025 :
    rowColumnCheck integerGrams directData pair2212 2025 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair2025
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair2025
      56 56 45 45 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2212.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair2025
        2212 2025 0 0 56 45 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3797 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 45 45 56
        18 2 23 26 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3797 ordered_query3071
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2212_2047 :
    rowColumnCheck integerGrams directData pair2212 2047 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair2047
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair2047
      56 56 46 46 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2212.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair2047
        2212 2047 0 0 56 46 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3798 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 46 46 56
        16 1 29 39 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3798 ordered_query3138
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1199 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2212_2068 :
    rowColumnCheck integerGrams directData pair2212 2068 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair2068
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair2068
      56 56 47 47 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2212.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair2068
        2212 2068 0 0 56 47 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3799 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 47 47 56
        32 1 18 8 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3799 ordered_query3205
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0728 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2212_2088 :
    rowColumnCheck integerGrams directData pair2212 2088 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair2088
    2088 pair_query2088.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair2088
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair2088
      56 56 48 48 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2212.permutations pair_query2088.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair2088
        2212 2088 0 0 56 48 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query2088
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3800 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 48 48 56
        40 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3800 ordered_query3272
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2212_2107 :
    rowColumnCheck integerGrams directData pair2212 2107 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair2107
    2107 pair_query2107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair2107
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair2107
      56 56 49 49 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2212.permutations pair_query2107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair2107
        2212 2107 0 0 56 49 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query2107
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3801 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 49 49 56
        168 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3801 ordered_query3339
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2212_2125 :
    rowColumnCheck integerGrams directData pair2212 2125 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair2125
    2125 pair_query2125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair2125
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair2125
      56 56 50 50 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2212.permutations pair_query2125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair2125
        2212 2125 0 0 56 50 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query2125
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3802 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 50 50 56
        160 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3802 ordered_query3406
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2212_2142 :
    rowColumnCheck integerGrams directData pair2212 2142 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair2142
    2142 pair_query2142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair2142
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair2142
      56 56 51 51 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2212.permutations pair_query2142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair2142
        2212 2142 0 0 56 51 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query2142
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3803 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 51 51 56
        36 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3803 ordered_query3473
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2212_2158 :
    rowColumnCheck integerGrams directData pair2212 2158 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair2158
    2158 pair_query2158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair2158
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair2158
      56 56 52 52 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2212.permutations pair_query2158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair2158
        2212 2158 0 0 56 52 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query2158
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3804 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 52 52 56
        100 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3804 ordered_query3540
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2212_2173 :
    rowColumnCheck integerGrams directData pair2212 2173 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair2173
    2173 pair_query2173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair2173
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair2173
      56 56 53 53 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2212.permutations pair_query2173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair2173
        2212 2173 0 0 56 53 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query2173
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3805 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 53 53 56
        96 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3805 ordered_query3607
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2212_2187 :
    rowColumnCheck integerGrams directData pair2212 2187 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair2187
    2187 pair_query2187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair2187
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair2187
      56 56 54 54 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2212.permutations pair_query2187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair2187
        2212 2187 0 0 56 54 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query2187
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3806 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 54 54 56
        34 1 38 28 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3806 ordered_query3674
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1548 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2212_2200 :
    rowColumnCheck integerGrams directData pair2212 2200 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair2200
    2200 pair_query2200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair2200
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair2200
      56 56 55 55 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2212.permutations pair_query2200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair2200
        2212 2200 0 0 56 55 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query2200
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3807 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 55 55 56
        2 1 38 28 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3807 ordered_query3741
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1548 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2212_2212 :
    rowColumnCheck integerGrams directData pair2212 2212 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair2212
    2212 pair_query2212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair2212
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair2212
      56 56 56 56 128695636848020381690104523970
      38362529847845864109895476030
      pair_query2212.permutations pair_query2212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair2212
        2212 2212 0 0 56 56 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query2212
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3808 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 56 56 56
        0 0 56 56 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query3808 ordered_query3808
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3808 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_2212_2223 :
    rowColumnCheck integerGrams directData pair2212 2223 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair2223
    2223 pair_query2223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair2223
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair2223
      56 56 57 57 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2212.permutations pair_query2223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair2223
        2212 2223 0 0 56 57 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query2223
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3809 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 57 57 56
        33 2 21 24 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3809 ordered_query3875
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2212_2233 :
    rowColumnCheck integerGrams directData pair2212 2233 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair2233
    2233 pair_query2233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair2233
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair2233
      56 56 58 58 234991000459037721666828060
      23630461384664711678333171940
      pair_query2212.permutations pair_query2233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair2233
        2212 2233 0 0 56 58 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query2233
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3810 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 58 58 56
        41 3 15 16 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3810 ordered_query3942
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2212_2242 :
    rowColumnCheck integerGrams directData pair2212 2242 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair2242
    2242 pair_query2242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair2242
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair2242
      56 56 59 59 234991000459037721666828060
      23630461384664711678333171940
      pair_query2212.permutations pair_query2242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair2242
        2212 2242 0 0 56 59 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query2242
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3811 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 59 59 56
        169 3 15 16 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3811 ordered_query4009
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2212_2250 :
    rowColumnCheck integerGrams directData pair2212 2250 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair2250
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair2250
      56 56 60 60 234991000459037721666828060
      23630461384664711678333171940
      pair_query2212.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair2250
        2212 2250 0 0 56 60 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3812 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 60 60 56
        161 3 15 16 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3812 ordered_query4076
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2212_2257 :
    rowColumnCheck integerGrams directData pair2212 2257 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair2257
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair2257
      56 56 61 61 234991000459037721666828060
      23630461384664711678333171940
      pair_query2212.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair2257
        2212 2257 0 0 56 61 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3813 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 61 61 56
        37 3 15 16 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3813 ordered_query4143
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2212_2263 :
    rowColumnCheck integerGrams directData pair2212 2263 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair2263
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair2263
      56 56 62 62 234991000459037721666828060
      23630461384664711678333171940
      pair_query2212.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair2263
        2212 2263 0 0 56 62 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3814 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 62 62 56
        101 3 15 16 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3814 ordered_query4210
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2212_2268 :
    rowColumnCheck integerGrams directData pair2212 2268 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair2268
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair2268
      56 56 63 63 234991000459037721666828060
      23630461384664711678333171940
      pair_query2212.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair2268
        2212 2268 0 0 56 63 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3815 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 63 63 56
        97 3 15 16 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3815 ordered_query4277
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2212_2272 :
    rowColumnCheck integerGrams directData pair2212 2272 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair2272
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair2272
      56 56 64 64 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2212.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair2272
        2212 2272 0 0 56 64 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3816 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 64 64 56
        35 2 23 26 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3816 ordered_query4344
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2212_2275 :
    rowColumnCheck integerGrams directData pair2212 2275 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair2275
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair2275
      56 56 65 65 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2212.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair2275
        2212 2275 0 0 56 65 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3817 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 65 65 56
        3 2 23 26 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3817 ordered_query4411
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2212_2277 :
    rowColumnCheck integerGrams directData pair2212 2277 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair2277
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair2277
      56 56 66 66 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2212.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair2277
        2212 2277 0 0 56 66 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3818 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 66 66 56
        1 1 29 39 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3818 ordered_query4478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1199 (by decide +kernel))
  · exact scalar065_08

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
