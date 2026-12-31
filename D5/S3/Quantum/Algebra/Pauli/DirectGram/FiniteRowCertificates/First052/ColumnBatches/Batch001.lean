/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First052/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First052/ColumnBatches/Batch001.coefficient_2158_1717
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2158_1717 :
    rowColumnCheck integerGrams directData pair2158 1717 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1717
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair1717
      52 52 34 34 234991000459037721666828060
      23630461384664711678333171940
      pair_query2158.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair1717
        2158 1717 0 0 52 34 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3518 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 34 34 52
        113 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3518 ordered_query2330
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2158_1750 :
    rowColumnCheck integerGrams directData pair2158 1750 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1750
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair1750
      52 52 35 35 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2158.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair1750
        2158 1750 0 0 52 35 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3519 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 35 35 52
        49 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3519 ordered_query2397
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2158_1782 :
    rowColumnCheck integerGrams directData pair2158 1782 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1782
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair1782
      52 52 36 36 234991000459037721666828060
      23630461384664711678333171940
      pair_query2158.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair1782
        2158 1782 0 0 52 36 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3520 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 36 36 52
        53 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3520 ordered_query2464
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2158_1813 :
    rowColumnCheck integerGrams directData pair2158 1813 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1813
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair1813
      52 52 37 37 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2158.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair1813
        2158 1813 0 0 52 37 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3521 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 37 37 52
        84 2 21 24 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3521 ordered_query2531
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2158_1843 :
    rowColumnCheck integerGrams directData pair2158 1843 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1843
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair1843
      52 52 38 38 234991000459037721666828060
      23630461384664711678333171940
      pair_query2158.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair1843
        2158 1843 0 0 52 38 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3522 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 38 38 52
        92 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3522 ordered_query2598
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2158_1872 :
    rowColumnCheck integerGrams directData pair2158 1872 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1872
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair1872
      52 52 39 39 234991000459037721666828060
      23630461384664711678333171940
      pair_query2158.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair1872
        2158 1872 0 0 52 39 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 39 39 52
        220 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3523 ordered_query2665
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2158_1900 :
    rowColumnCheck integerGrams directData pair2158 1900 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair1900
      52 52 40 40 234991000459037721666828060
      23630461384664711678333171940
      pair_query2158.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair1900
        2158 1900 0 0 52 40 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 40 40 52
        212 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3524 ordered_query2732
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2158_1927 :
    rowColumnCheck integerGrams directData pair2158 1927 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1927
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair1927
      52 52 41 41 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2158.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair1927
        2158 1927 0 0 52 41 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 41 41 52
        80 2 22 27 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3525 ordered_query2799
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2158_1953 :
    rowColumnCheck integerGrams directData pair2158 1953 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1953
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair1953
      52 52 42 42 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2158.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair1953
        2158 1953 0 0 52 42 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3526 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 42 42 52
        16 1 25 35 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3526 ordered_query2866
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1035 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2158_1978 :
    rowColumnCheck integerGrams directData pair2158 1978 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1978
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair1978
      52 52 43 43 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2158.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair1978
        2158 1978 0 0 52 43 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 43 43 52
        20 2 22 27 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3527 ordered_query2933
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2158_2002 :
    rowColumnCheck integerGrams directData pair2158 2002 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2002
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair2002
      52 52 44 44 234991000459037721666828060
      23630461384664711678333171940
      pair_query2158.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair2002
        2158 2002 0 0 52 44 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 44 44 52
        86 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3528 ordered_query3000
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2158_2025 :
    rowColumnCheck integerGrams directData pair2158 2025 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2025
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair2025
      52 52 45 45 234991000459037721666828060
      23630461384664711678333171940
      pair_query2158.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair2025
        2158 2025 0 0 52 45 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 45 45 52
        118 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3529 ordered_query3067
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2158_2047 :
    rowColumnCheck integerGrams directData pair2158 2047 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2047
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair2047
      52 52 46 46 234991000459037721666828060
      23630461384664711678333171940
      pair_query2158.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair2047
        2158 2047 0 0 52 46 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3530 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 46 46 52
        116 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3530 ordered_query3134
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2158_2068 :
    rowColumnCheck integerGrams directData pair2158 2068 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2068
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair2068
      52 52 47 47 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2158.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair2068
        2158 2068 0 0 52 47 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 47 47 52
        68 1 18 8 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3531 ordered_query3201
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0728 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2158_2088 :
    rowColumnCheck integerGrams directData pair2158 2088 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair2088
    2088 pair_query2088.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2088
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair2088
      52 52 48 48 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2158.permutations pair_query2088.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair2088
        2158 2088 0 0 52 48 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query2088
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3532 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 48 48 52
        76 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3532 ordered_query3268
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2158_2107 :
    rowColumnCheck integerGrams directData pair2158 2107 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair2107
    2107 pair_query2107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2107
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair2107
      52 52 49 49 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2158.permutations pair_query2107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair2107
        2158 2107 0 0 52 49 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query2107
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3533 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 49 49 52
        204 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3533 ordered_query3335
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2158_2125 :
    rowColumnCheck integerGrams directData pair2158 2125 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair2125
    2125 pair_query2125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2125
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair2125
      52 52 50 50 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2158.permutations pair_query2125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair2125
        2158 2125 0 0 52 50 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query2125
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3534 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 50 50 52
        196 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3534 ordered_query3402
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2158_2142 :
    rowColumnCheck integerGrams directData pair2158 2142 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair2142
    2142 pair_query2142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2142
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair2142
      52 52 51 51 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2158.permutations pair_query2142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair2142
        2158 2142 0 0 52 51 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query2142
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3535 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 51 51 52
        64 1 28 38 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3535 ordered_query3469
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1158 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2158_2158 :
    rowColumnCheck integerGrams directData pair2158 2158 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair2158
    2158 pair_query2158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2158
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair2158
      52 52 52 52 128695636848020381690104523970
      38362529847845864109895476030
      pair_query2158.permutations pair_query2158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair2158
        2158 2158 0 0 52 52 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query2158
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3536 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 52 52 52
        0 0 52 52 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query3536 ordered_query3536
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3536 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_2158_2173 :
    rowColumnCheck integerGrams directData pair2158 2173 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair2173
    2173 pair_query2173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2173
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair2173
      52 52 53 53 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2158.permutations pair_query2173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair2173
        2158 2173 0 0 52 53 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query2173
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3537 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 53 53 52
        4 1 28 38 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3537 ordered_query3603
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1158 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2158_2187 :
    rowColumnCheck integerGrams directData pair2158 2187 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair2187
    2187 pair_query2187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2187
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair2187
      52 52 54 54 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2158.permutations pair_query2187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair2187
        2158 2187 0 0 52 54 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query2187
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3538 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 54 54 52
        70 2 6 15 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3538 ordered_query3670
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0183 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2158_2200 :
    rowColumnCheck integerGrams directData pair2158 2200 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair2200
    2200 pair_query2200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2200
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair2200
      52 52 55 55 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2158.permutations pair_query2200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair2200
        2158 2200 0 0 52 55 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query2200
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3539 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 55 55 52
        102 2 6 15 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3539 ordered_query3737
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0183 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2158_2212 :
    rowColumnCheck integerGrams directData pair2158 2212 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair2212
    2212 pair_query2212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2212
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair2212
      52 52 56 56 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2158.permutations pair_query2212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair2212
        2158 2212 0 0 52 56 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query2212
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3540 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 56 56 52
        100 2 6 15 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3540 ordered_query3804
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0183 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2158_2223 :
    rowColumnCheck integerGrams directData pair2158 2223 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair2223
    2223 pair_query2223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2223
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair2223
      52 52 57 57 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2158.permutations pair_query2223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair2223
        2158 2223 0 0 52 57 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query2223
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 57 57 52
        69 2 21 24 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3541 ordered_query3871
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2158_2233 :
    rowColumnCheck integerGrams directData pair2158 2233 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair2233
    2233 pair_query2233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2233
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair2233
      52 52 58 58 234991000459037721666828060
      23630461384664711678333171940
      pair_query2158.permutations pair_query2233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair2233
        2158 2233 0 0 52 58 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query2233
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 58 58 52
        77 3 15 16 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3542 ordered_query3938
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2158_2242 :
    rowColumnCheck integerGrams directData pair2158 2242 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair2242
    2242 pair_query2242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2242
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair2242
      52 52 59 59 234991000459037721666828060
      23630461384664711678333171940
      pair_query2158.permutations pair_query2242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair2242
        2158 2242 0 0 52 59 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query2242
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3543 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 59 59 52
        205 3 15 16 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3543 ordered_query4005
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2158_2250 :
    rowColumnCheck integerGrams directData pair2158 2250 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2250
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair2250
      52 52 60 60 234991000459037721666828060
      23630461384664711678333171940
      pair_query2158.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair2250
        2158 2250 0 0 52 60 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3544 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 60 60 52
        197 3 15 16 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3544 ordered_query4072
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2158_2257 :
    rowColumnCheck integerGrams directData pair2158 2257 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2257
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair2257
      52 52 61 61 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2158.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair2257
        2158 2257 0 0 52 61 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3545 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 61 61 52
        65 2 22 27 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3545 ordered_query4139
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2158_2263 :
    rowColumnCheck integerGrams directData pair2158 2263 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2263
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair2263
      52 52 62 62 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2158.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair2263
        2158 2263 0 0 52 62 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3546 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 62 62 52
        1 1 25 35 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3546 ordered_query4206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1035 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2158_2268 :
    rowColumnCheck integerGrams directData pair2158 2268 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2268
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair2268
      52 52 63 63 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2158.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair2268
        2158 2268 0 0 52 63 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3547 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 63 63 52
        5 2 22 27 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3547 ordered_query4273
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2158_2272 :
    rowColumnCheck integerGrams directData pair2158 2272 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2272
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair2272
      52 52 64 64 234991000459037721666828060
      23630461384664711678333171940
      pair_query2158.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair2272
        2158 2272 0 0 52 64 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3548 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 64 64 52
        71 3 14 17 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3548 ordered_query4340
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2158_2275 :
    rowColumnCheck integerGrams directData pair2158 2275 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2275
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair2275
      52 52 65 65 234991000459037721666828060
      23630461384664711678333171940
      pair_query2158.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair2275
        2158 2275 0 0 52 65 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3549 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 65 65 52
        103 3 14 17 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3549 ordered_query4407
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2158_2277 :
    rowColumnCheck integerGrams directData pair2158 2277 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2277
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair2277
      52 52 66 66 234991000459037721666828060
      23630461384664711678333171940
      pair_query2158.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair2277
        2158 2277 0 0 52 66 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 66 66 52
        101 3 14 17 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3550 ordered_query4474
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
