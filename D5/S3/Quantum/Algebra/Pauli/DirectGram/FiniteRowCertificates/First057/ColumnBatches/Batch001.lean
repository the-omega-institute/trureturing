/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First057/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First057/ColumnBatches/Batch001.coefficient_2223_1717
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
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

theorem coefficient_2223_1717 :
    rowColumnCheck integerGrams directData pair2223 1717 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair1717
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair1717
      57 57 34 34 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2223.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair1717
        2223 1717 0 0 57 34 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3853 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 34 34 57
        52 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3853 ordered_query2335
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2223_1750 :
    rowColumnCheck integerGrams directData pair2223 1750 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair1750
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair1750
      57 57 35 35 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2223.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair1750
        2223 1750 0 0 57 35 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3854 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 35 35 57
        116 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3854 ordered_query2402
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2223_1782 :
    rowColumnCheck integerGrams directData pair2223 1782 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair1782
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair1782
      57 57 36 36 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2223.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair1782
        2223 1782 0 0 57 36 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3855 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 36 36 57
        112 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3855 ordered_query2469
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2223_1813 :
    rowColumnCheck integerGrams directData pair2223 1813 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair1813
    23865452385123749400000000000 0 (-1)
    (25832553173654386402598133240 + (-1967100788530637002598133240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair1813
      57 57 37 37 25832553173654386402598133240
      (-1967100788530637002598133240)
      pair_query2223.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair1813
        2223 1813 0 0 57 37 67
        1 1 25832553173654386402598133240 25832553173654386402598133240
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3856 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 37 37 57
        17 1 30 20 40
        (-1) (-1) (-1967100788530637002598133240) (-1967100788530637002598133240) IntegerQuarticData.mixed1
        ordered_query3856 ordered_query2536
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1220 (by decide +kernel))
  · exact scalar057_00

theorem coefficient_2223_1843 :
    rowColumnCheck integerGrams directData pair2223 1843 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair1843
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair1843
      57 57 38 38 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2223.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair1843
        2223 1843 0 0 57 38 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3857 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 38 38 57
        25 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3857 ordered_query2603
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2223_1872 :
    rowColumnCheck integerGrams directData pair2223 1872 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair1872
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair1872
      57 57 39 39 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2223.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair1872
        2223 1872 0 0 57 39 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3858 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 39 39 57
        153 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3858 ordered_query2670
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2223_1900 :
    rowColumnCheck integerGrams directData pair2223 1900 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair1900
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair1900
      57 57 40 40 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2223.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair1900
        2223 1900 0 0 57 40 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3859 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 40 40 57
        145 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3859 ordered_query2737
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2223_1927 :
    rowColumnCheck integerGrams directData pair2223 1927 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair1927
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair1927
      57 57 41 41 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2223.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair1927
        2223 1927 0 0 57 41 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3860 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 41 41 57
        21 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3860 ordered_query2804
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2223_1953 :
    rowColumnCheck integerGrams directData pair2223 1953 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair1953
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair1953
      57 57 42 42 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2223.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair1953
        2223 1953 0 0 57 42 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3861 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 42 42 57
        85 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3861 ordered_query2871
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2223_1978 :
    rowColumnCheck integerGrams directData pair2223 1978 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair1978
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair1978
      57 57 43 43 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2223.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair1978
        2223 1978 0 0 57 43 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3862 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 43 43 57
        81 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3862 ordered_query2938
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2223_2002 :
    rowColumnCheck integerGrams directData pair2223 2002 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair2002
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair2002
      57 57 44 44 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2223.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair2002
        2223 2002 0 0 57 44 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3863 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 44 44 57
        19 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3863 ordered_query3005
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2223_2025 :
    rowColumnCheck integerGrams directData pair2223 2025 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair2025
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair2025
      57 57 45 45 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2223.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair2025
        2223 2025 0 0 57 45 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3864 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 45 45 57
        51 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3864 ordered_query3072
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2223_2047 :
    rowColumnCheck integerGrams directData pair2223 2047 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair2047
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair2047
      57 57 46 46 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2223.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair2047
        2223 2047 0 0 57 46 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3865 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 46 46 57
        49 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3865 ordered_query3139
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2223_2068 :
    rowColumnCheck integerGrams directData pair2223 2068 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair2068
    23865452385123749400000000000 0 (-1)
    (25832553173654386402598133240 + (-1967100788530637002598133240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair2068
      57 57 47 47 25832553173654386402598133240
      (-1967100788530637002598133240)
      pair_query2223.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair2068
        2223 2068 0 0 57 47 67
        1 1 25832553173654386402598133240 25832553173654386402598133240
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3866 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 47 47 57
        1 1 30 20 40
        1 1 (-1967100788530637002598133240) (-1967100788530637002598133240) IntegerQuarticData.mixed1
        ordered_query3866 ordered_query3206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1220 (by decide +kernel))
  · exact scalar057_00

theorem coefficient_2223_2088 :
    rowColumnCheck integerGrams directData pair2223 2088 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair2088
    2088 pair_query2088.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair2088
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair2088
      57 57 48 48 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2223.permutations pair_query2088.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair2088
        2223 2088 0 0 57 48 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query2088
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3867 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 48 48 57
        9 2 24 21 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3867 ordered_query3273
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2223_2107 :
    rowColumnCheck integerGrams directData pair2223 2107 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair2107
    2107 pair_query2107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair2107
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair2107
      57 57 49 49 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2223.permutations pair_query2107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair2107
        2223 2107 0 0 57 49 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query2107
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3868 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 49 49 57
        137 2 24 21 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3868 ordered_query3340
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2223_2125 :
    rowColumnCheck integerGrams directData pair2223 2125 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair2125
    2125 pair_query2125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair2125
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair2125
      57 57 50 50 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2223.permutations pair_query2125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair2125
        2223 2125 0 0 57 50 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query2125
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3869 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 50 50 57
        129 2 24 21 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3869 ordered_query3407
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2223_2142 :
    rowColumnCheck integerGrams directData pair2223 2142 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair2142
    2142 pair_query2142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair2142
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair2142
      57 57 51 51 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2223.permutations pair_query2142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair2142
        2223 2142 0 0 57 51 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query2142
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3870 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 51 51 57
        5 2 24 21 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3870 ordered_query3474
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2223_2158 :
    rowColumnCheck integerGrams directData pair2223 2158 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair2158
    2158 pair_query2158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair2158
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair2158
      57 57 52 52 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2223.permutations pair_query2158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair2158
        2223 2158 0 0 57 52 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query2158
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3871 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 52 52 57
        69 2 24 21 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3871 ordered_query3541
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2223_2173 :
    rowColumnCheck integerGrams directData pair2223 2173 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair2173
    2173 pair_query2173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair2173
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair2173
      57 57 53 53 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2223.permutations pair_query2173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair2173
        2223 2173 0 0 57 53 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query2173
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3872 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 53 53 57
        65 2 24 21 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3872 ordered_query3608
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2223_2187 :
    rowColumnCheck integerGrams directData pair2223 2187 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair2187
    2187 pair_query2187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair2187
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair2187
      57 57 54 54 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2223.permutations pair_query2187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair2187
        2223 2187 0 0 57 54 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query2187
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3873 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 54 54 57
        3 2 24 21 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3873 ordered_query3675
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2223_2200 :
    rowColumnCheck integerGrams directData pair2223 2200 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair2200
    2200 pair_query2200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair2200
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair2200
      57 57 55 55 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2223.permutations pair_query2200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair2200
        2223 2200 0 0 57 55 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query2200
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3874 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 55 55 57
        35 2 24 21 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3874 ordered_query3742
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2223_2212 :
    rowColumnCheck integerGrams directData pair2223 2212 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair2212
    2212 pair_query2212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair2212
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair2212
      57 57 56 56 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2223.permutations pair_query2212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair2212
        2223 2212 0 0 57 56 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query2212
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3875 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 56 56 57
        33 2 24 21 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3875 ordered_query3809
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2223_2223 :
    rowColumnCheck integerGrams directData pair2223 2223 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair2223
    2223 pair_query2223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair2223
    23865452385123749400000000000 8 1
    (92080178665131936392628204690 + 74977988030734309407371795310)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair2223
      57 57 57 57 92080178665131936392628204690
      74977988030734309407371795310
      pair_query2223.permutations pair_query2223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair2223
        2223 2223 0 0 57 57 67
        1 1 92080178665131936392628204690 92080178665131936392628204690
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query2223
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3876 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 57 57
        0 0 57 57 67
        1 1 74977988030734309407371795310 74977988030734309407371795310 IntegerQuarticData.mixed0
        ordered_query3876 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3876 (by decide +kernel))
  · exact scalar057_07

theorem coefficient_2223_2233 :
    rowColumnCheck integerGrams directData pair2223 2233 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair2233
    2233 pair_query2233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair2233
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair2233
      57 57 58 58 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2223.permutations pair_query2233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair2233
        2223 2233 0 0 57 58 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query2233
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3877 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 58 58 57
        8 1 9 19 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3877 ordered_query3943
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0379 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2223_2242 :
    rowColumnCheck integerGrams directData pair2223 2242 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair2242
    2242 pair_query2242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair2242
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair2242
      57 57 59 59 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2223.permutations pair_query2242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair2242
        2223 2242 0 0 57 59 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query2242
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3878 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 59 59 57
        136 1 9 19 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3878 ordered_query4010
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0379 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2223_2250 :
    rowColumnCheck integerGrams directData pair2223 2250 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair2250
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair2250
      57 57 60 60 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2223.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair2250
        2223 2250 0 0 57 60 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3879 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 60 60 57
        128 1 9 19 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3879 ordered_query4077
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0379 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2223_2257 :
    rowColumnCheck integerGrams directData pair2223 2257 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair2257
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair2257
      57 57 61 61 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2223.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair2257
        2223 2257 0 0 57 61 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3880 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 61 61 57
        4 1 9 19 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3880 ordered_query4144
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0379 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2223_2263 :
    rowColumnCheck integerGrams directData pair2223 2263 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair2263
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair2263
      57 57 62 62 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2223.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair2263
        2223 2263 0 0 57 62 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3881 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 62 62 57
        68 1 9 19 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3881 ordered_query4211
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0379 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2223_2268 :
    rowColumnCheck integerGrams directData pair2223 2268 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair2268
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair2268
      57 57 63 63 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2223.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair2268
        2223 2268 0 0 57 63 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3882 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 63 63 57
        64 1 9 19 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3882 ordered_query4278
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0379 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2223_2272 :
    rowColumnCheck integerGrams directData pair2223 2272 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair2272
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair2272
      57 57 64 64 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2223.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair2272
        2223 2272 0 0 57 64 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3883 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 64 64 57
        2 1 9 19 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3883 ordered_query4345
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0379 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2223_2275 :
    rowColumnCheck integerGrams directData pair2223 2275 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair2275
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair2275
      57 57 65 65 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2223.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair2275
        2223 2275 0 0 57 65 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3884 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 65 65 57
        34 1 9 19 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3884 ordered_query4412
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0379 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2223_2277 :
    rowColumnCheck integerGrams directData pair2223 2277 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair2277
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair2277
      57 57 66 66 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2223.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair2277
        2223 2277 0 0 57 66 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3885 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 66 66 57
        32 1 9 19 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3885 ordered_query4479
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0379 (by decide +kernel))
  · exact scalar065_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
