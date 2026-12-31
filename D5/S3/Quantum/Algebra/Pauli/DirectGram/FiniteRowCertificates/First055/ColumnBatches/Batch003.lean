/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First055/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First055/ColumnBatches/Batch003.coefficient_2202_0045
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2202_0045 :
    rowColumnCheck integerGrams directData pair2202 45 = true := by
  apply row_decoded_column integerGrams directData pair2202 pair0045
    45 pair_query0045.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2202 pair0045
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2202 pair0045
      55 57 0 45 0
      0 0 0 0
      pair_query2202.permutations pair_query0045.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2202 pair0045
        2202 45 35 2 11 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2202 pair_query0045
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 0 45 57
        51 2 17 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3685 ordered_query3072
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 45 0 57
        16 1 28 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3730 ordered_query0057
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 0 45 55
        16 1 10 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3819 ordered_query3070
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 45 0 55
        51 2 24 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3864 ordered_query0055
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2202_0982 :
    rowColumnCheck integerGrams directData pair2202 982 = true := by
  apply row_decoded_column integerGrams directData pair2202 pair0982
    982 pair_query0982.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2202 pair0982
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2202 pair0982
      55 57 16 46 (-181455657647865285794310501300)
      34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165
      pair_query2202.permutations pair_query0982.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2202 pair0982
        2202 982 35 2 11 8 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query2202 pair_query0982
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 16 46 57
        49 2 18 21 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3701 ordered_query3139
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 46 16 57
        18 2 22 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3731 ordered_query1129
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 16 46 55
        18 2 10 27 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3835 ordered_query3137
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 46 16 55
        49 2 24 9 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query3865 ordered_query1127
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
  · exact scalar056_08

theorem coefficient_2202_1302 :
    rowColumnCheck integerGrams directData pair2202 1302 = true := by
  apply row_decoded_column integerGrams directData pair2202 pair1302
    1302 pair_query1302.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2202 pair1302
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2202 pair1302
      55 57 23 37 0
      0 0 0 0
      pair_query2202.permutations pair_query1302.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2202 pair1302
        2202 1302 35 2 11 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2202 pair_query1302
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 23 37 57
        17 1 18 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3708 ordered_query2536
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0740 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 37 23 57
        50 2 21 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3722 ordered_query1598
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0589 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 23 37 55
        50 2 10 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3842 ordered_query2534
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 37 23 55
        17 1 30 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3856 ordered_query1596
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1208 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2202_1346 :
    rowColumnCheck integerGrams directData pair2202 1346 = true := by
  apply row_decoded_column integerGrams directData pair2202 pair1346
    1346 pair_query1346.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2202 pair1346
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2202 pair1346
      55 57 24 38 0
      0 0 0 0
      pair_query2202.permutations pair_query1346.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2202 pair1346
        2202 1346 35 2 11 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2202 pair_query1346
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 24 38 57
        25 2 15 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3709 ordered_query2603
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 38 24 57
        58 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3723 ordered_query1665
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 24 38 55
        58 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3843 ordered_query2601
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 38 24 55
        25 2 24 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3857 ordered_query1663
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2202_1389 :
    rowColumnCheck integerGrams directData pair2202 1389 = true := by
  apply row_decoded_column integerGrams directData pair2202 pair1389
    1389 pair_query1389.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2202 pair1389
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2202 pair1389
      55 57 25 39 0
      0 0 0 0
      pair_query2202.permutations pair_query1389.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2202 pair1389
        2202 1389 35 2 11 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2202 pair_query1389
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 25 39 57
        153 2 15 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3710 ordered_query2670
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 39 25 57
        186 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3724 ordered_query1732
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 25 39 55
        186 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3844 ordered_query2668
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 39 25 55
        153 2 24 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3858 ordered_query1730
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2202_1431 :
    rowColumnCheck integerGrams directData pair2202 1431 = true := by
  apply row_decoded_column integerGrams directData pair2202 pair1431
    1431 pair_query1431.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2202 pair1431
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2202 pair1431
      55 57 26 40 0
      0 0 0 0
      pair_query2202.permutations pair_query1431.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2202 pair1431
        2202 1431 35 2 11 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2202 pair_query1431
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 26 40 57
        145 2 15 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3711 ordered_query2737
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 40 26 57
        178 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3725 ordered_query1799
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 26 40 55
        178 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3845 ordered_query2735
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 40 26 55
        145 2 24 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3859 ordered_query1797
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2202_1472 :
    rowColumnCheck integerGrams directData pair2202 1472 = true := by
  apply row_decoded_column integerGrams directData pair2202 pair1472
    1472 pair_query1472.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2202 pair1472
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2202 pair1472
      55 57 27 41 0
      0 0 0 0
      pair_query2202.permutations pair_query1472.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2202 pair1472
        2202 1472 35 2 11 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2202 pair_query1472
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 27 41 57
        21 2 15 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3712 ordered_query2804
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 41 27 57
        54 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3726 ordered_query1866
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 27 41 55
        54 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3846 ordered_query2802
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 41 27 55
        21 2 24 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3860 ordered_query1864
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2202_1512 :
    rowColumnCheck integerGrams directData pair2202 1512 = true := by
  apply row_decoded_column integerGrams directData pair2202 pair1512
    1512 pair_query1512.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2202 pair1512
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2202 pair1512
      55 57 28 42 0
      0 0 0 0
      pair_query2202.permutations pair_query1512.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2202 pair1512
        2202 1512 35 2 11 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2202 pair_query1512
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 28 42 57
        85 2 15 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3713 ordered_query2871
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 42 28 57
        118 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3727 ordered_query1933
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 28 42 55
        118 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3847 ordered_query2869
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 42 28 55
        85 2 24 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3861 ordered_query1931
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2202_1551 :
    rowColumnCheck integerGrams directData pair2202 1551 = true := by
  apply row_decoded_column integerGrams directData pair2202 pair1551
    1551 pair_query1551.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2202 pair1551
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2202 pair1551
      55 57 29 43 0
      0 0 0 0
      pair_query2202.permutations pair_query1551.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2202 pair1551
        2202 1551 35 2 11 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2202 pair_query1551
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 29 43 57
        81 2 15 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3714 ordered_query2938
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 43 29 57
        114 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3728 ordered_query2000
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 29 43 55
        114 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3848 ordered_query2936
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 43 29 55
        81 2 24 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3862 ordered_query1998
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2202_1589 :
    rowColumnCheck integerGrams directData pair2202 1589 = true := by
  apply row_decoded_column integerGrams directData pair2202 pair1589
    1589 pair_query1589.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2202 pair1589
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2202 pair1589
      55 57 30 44 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query2202.permutations pair_query1589.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2202 pair1589
        2202 1589 35 2 11 9 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query2202 pair_query1589
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 30 44 57
        19 2 18 21 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3715 ordered_query3005
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 44 30 57
        48 2 22 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3729 ordered_query2067
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 30 44 55
        48 2 10 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3849 ordered_query3003
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 44 30 55
        19 2 24 9 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query3863 ordered_query2065
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_2202_2086 :
    rowColumnCheck integerGrams directData pair2202 2086 = true := by
  apply row_decoded_column integerGrams directData pair2202 pair2086
    2086 pair_query2086.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2202 pair2086
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2202 pair2086
      55 57 47 65 (-184442809528552495319483134050)
      56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365
      pair_query2202.permutations pair_query2086.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2202 pair2086
        2202 2086 35 2 11 10 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query2202 pair_query2086
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 47 65 57
        34 1 18 19 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3732 ordered_query4412
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0739 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 65 47 57
        1 1 28 20 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3750 ordered_query3206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 47 65 55
        1 1 30 38 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3866 ordered_query4410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 65 47 55
        34 1 9 8 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query3884 ordered_query3204
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0368 (by decide +kernel))
  · exact scalar056_09

theorem coefficient_2202_2199 :
    rowColumnCheck integerGrams directData pair2202 2199 = true := by
  apply row_decoded_column integerGrams directData pair2202 pair2199
    2199 pair_query2199.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2202 pair2199
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2202 pair2199
      55 57 54 66 0
      0 0 0 0
      pair_query2202.permutations pair_query2199.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2202 pair2199
        2202 2199 35 2 11 12 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2202 pair_query2199
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 54 66 57
        32 1 28 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3739 ordered_query4479
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 66 54 57
        3 2 22 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3751 ordered_query3675
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 54 66 55
        3 2 24 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3873 ordered_query4477
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 66 54 55
        32 1 9 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3885 ordered_query3673
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0398 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2202_2202 :
    rowColumnCheck integerGrams directData pair2202 2202 = true := by
  apply row_decoded_column integerGrams directData pair2202 pair2202
    2202 pair_query2202.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2202 pair2202
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2202 pair2202
      55 57 55 57 189990869593946265238772052675
      (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980)
      pair_query2202.permutations pair_query2202.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2202 pair2202
        2202 2202 35 2 11 11 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query2202 pair_query2202
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 55 57 57
        0 0 55 57 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3740 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3742 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 57 55 57
        35 2 21 21 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3742 ordered_query3742
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 55 57 55
        35 2 24 24 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query3874 ordered_query3874
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0696 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 55 55
        0 0 57 55 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3876 ordered_query3740
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3874 (by decide +kernel))
  · exact scalar056_14

theorem coefficient_2202_2220 :
    rowColumnCheck integerGrams directData pair2202 2220 = true := by
  apply row_decoded_column integerGrams directData pair2202 pair2220
    2220 pair_query2220.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2202 pair2220
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2202 pair2220
      55 57 56 64 0
      0 0 0 0
      pair_query2202.permutations pair_query2220.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2202 pair2220
        2202 2220 35 2 11 13 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2202 pair_query2220
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 56 64 57
        2 1 28 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3741 ordered_query4345
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 64 56 57
        33 2 22 21 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3749 ordered_query3809
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 56 64 55
        33 2 24 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3875 ordered_query4343
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 64 56 55
        2 1 9 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3883 ordered_query3807
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0398 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2203_0111 :
    rowColumnCheck integerGrams directData pair2203 111 = true := by
  apply row_decoded_column integerGrams directData pair2203 pair0111
    111 pair_query0111.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2203 pair0111
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2203 pair0111
      55 58 1 45 0
      0 0 0 0
      pair_query2203.permutations pair_query0111.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2203 pair0111
        2203 111 43 3 8 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2203 pair_query0111
        holo_map043 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 1 45 58
        59 3 11 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3686 ordered_query3073
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 45 1 58
        16 1 28 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3730 ordered_query0125
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 1 45 55
        16 1 11 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3887 ordered_query3070
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0478 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 45 1 55
        59 3 16 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3931 ordered_query0122
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2203_1032 :
    rowColumnCheck integerGrams directData pair2203 1032 = true := by
  apply row_decoded_column integerGrams directData pair2203 pair1032
    1032 pair_query1032.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2203 pair1032
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2203 pair1032
      55 58 17 46 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2203.permutations pair_query1032.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2203 pair1032
        2203 1032 43 3 8 5 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2203 pair_query1032
        holo_map043 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 17 46 58
        57 3 12 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3702 ordered_query3140
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 46 17 58
        18 2 22 2 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3731 ordered_query1197
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0618 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 17 46 55
        18 2 11 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3903 ordered_query3137
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0335 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 46 17 55
        57 3 16 6 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3932 ordered_query1194
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2203_1303 :
    rowColumnCheck integerGrams directData pair2203 1303 = true := by
  apply row_decoded_column integerGrams directData pair2203 pair1303
    1303 pair_query1303.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2203 pair1303
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2203 pair1303
      55 58 23 38 0
      0 0 0 0
      pair_query2203.permutations pair_query1303.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2203 pair1303
        2203 1303 43 3 8 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2203 pair_query1303
        holo_map043 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 23 38 58
        17 1 18 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3708 ordered_query2604
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0741 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 38 23 58
        58 3 15 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3723 ordered_query1599
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 23 38 55
        58 3 8 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3909 ordered_query2601
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 38 23 55
        17 1 31 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3924 ordered_query1596
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1248 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2203_1345 :
    rowColumnCheck integerGrams directData pair2203 1345 = true := by
  apply row_decoded_column integerGrams directData pair2203 pair1345
    1345 pair_query1345.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2203 pair1345
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2203 pair1345
      55 58 24 37 0
      0 0 0 0
      pair_query2203.permutations pair_query1345.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2203 pair1345
        2203 1345 43 3 8 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2203 pair_query1345
        holo_map043 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 24 37 58
        25 2 15 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3709 ordered_query2537
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0440 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 37 24 58
        50 2 21 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3722 ordered_query1666
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0590 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 24 37 55
        50 2 11 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3910 ordered_query2534
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0332 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 37 24 55
        25 2 25 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3923 ordered_query1663
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0706 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2203_1390 :
    rowColumnCheck integerGrams directData pair2203 1390 = true := by
  apply row_decoded_column integerGrams directData pair2203 pair1390
    1390 pair_query1390.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2203 pair1390
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2203 pair1390
      55 58 25 40 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2203.permutations pair_query1390.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2203 pair1390
        2203 1390 43 3 8 3 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2203 pair_query1390
        holo_map043 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 25 40 58
        153 2 15 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3710 ordered_query2738
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0443 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 40 25 58
        178 3 15 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3725 ordered_query1733
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 25 40 55
        178 3 10 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3911 ordered_query2735
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 40 25 55
        153 2 26 6 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3926 ordered_query1730
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0734 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2203_1430 :
    rowColumnCheck integerGrams directData pair2203 1430 = true := by
  apply row_decoded_column integerGrams directData pair2203 pair1430
    1430 pair_query1430.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2203 pair1430
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2203 pair1430
      55 58 26 39 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2203.permutations pair_query1430.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2203 pair1430
        2203 1430 43 3 8 4 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2203 pair_query1430
        holo_map043 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 26 39 58
        145 2 15 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3711 ordered_query2671
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0442 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 39 26 58
        186 3 15 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3724 ordered_query1800
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 26 39 55
        186 3 9 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3912 ordered_query2668
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 39 26 55
        145 2 27 6 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3925 ordered_query1797
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0762 (by decide +kernel))
  · exact scalar056_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
