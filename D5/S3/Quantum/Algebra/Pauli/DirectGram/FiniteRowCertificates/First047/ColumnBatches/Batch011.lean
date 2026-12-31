/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/ColumnBatches/Batch011
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/ColumnBatches/Batch011.coefficient_2078_0037
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.MapsAndSupport050
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2078_0037 :
    rowColumnCheck integerGrams directData pair2078 37 = true := by
  apply row_decoded_column integerGrams directData pair2078 pair0037
    37 pair_query0037.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair0037
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2078 pair0037
      47 57 0 37 0
      0 0 0 0
      pair_query2078.permutations pair_query0037.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2078 pair0037
        2078 37 1 1 10 0 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2078 pair_query0037
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 0 37 57
        17 1 10 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3149 ordered_query2536
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0420 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 37 0 57
        16 1 20 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3186 ordered_query0057
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0800 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 0 37 47
        16 1 10 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3819 ordered_query2526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 37 0 47
        17 1 30 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3856 ordered_query0047
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1200 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2078_0104 :
    rowColumnCheck integerGrams directData pair2078 104 = true := by
  apply row_decoded_column integerGrams directData pair2078 pair0104
    104 pair_query0104.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair0104
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2078 pair0104
      47 57 1 38 0
      0 0 0 0
      pair_query2078.permutations pair_query0104.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2078 pair0104
        2078 104 1 1 10 1 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2078 pair_query0104
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 1 38 57
        25 2 10 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3150 ordered_query2603
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 38 1 57
        24 2 20 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3187 ordered_query0124
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0561 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 1 38 47
        24 2 10 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3820 ordered_query2593
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 38 1 47
        25 2 24 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3857 ordered_query0114
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2078_0170 :
    rowColumnCheck integerGrams directData pair2078 170 = true := by
  apply row_decoded_column integerGrams directData pair2078 pair0170
    170 pair_query0170.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair0170
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2078 pair0170
      47 57 2 39 0
      0 0 0 0
      pair_query2078.permutations pair_query0170.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2078 pair0170
        2078 170 1 1 10 2 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2078 pair_query0170
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 2 39 57
        153 2 10 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3151 ordered_query2670
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 39 2 57
        152 2 20 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3188 ordered_query0191
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0561 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 2 39 47
        152 2 10 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3821 ordered_query2660
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 39 2 47
        153 2 24 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3858 ordered_query0181
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2078_0235 :
    rowColumnCheck integerGrams directData pair2078 235 = true := by
  apply row_decoded_column integerGrams directData pair2078 pair0235
    235 pair_query0235.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair0235
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2078 pair0235
      47 57 3 40 0
      0 0 0 0
      pair_query2078.permutations pair_query0235.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2078 pair0235
        2078 235 1 1 10 3 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2078 pair_query0235
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 3 40 57
        145 2 10 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3152 ordered_query2737
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 40 3 57
        144 2 20 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3189 ordered_query0258
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0561 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 3 40 47
        144 2 10 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3822 ordered_query2727
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 40 3 47
        145 2 24 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3859 ordered_query0248
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2078_0299 :
    rowColumnCheck integerGrams directData pair2078 299 = true := by
  apply row_decoded_column integerGrams directData pair2078 pair0299
    299 pair_query0299.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair0299
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2078 pair0299
      47 57 4 41 0
      0 0 0 0
      pair_query2078.permutations pair_query0299.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2078 pair0299
        2078 299 1 1 10 4 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2078 pair_query0299
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 4 41 57
        21 2 10 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3153 ordered_query2804
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 41 4 57
        20 2 20 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3190 ordered_query0325
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0561 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 4 41 47
        20 2 10 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3823 ordered_query2794
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 41 4 47
        21 2 24 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3860 ordered_query0315
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2078_0542 :
    rowColumnCheck integerGrams directData pair2078 542 = true := by
  apply row_decoded_column integerGrams directData pair2078 pair0542
    542 pair_query0542.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair0542
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2078 pair0542
      47 57 8 42 0
      0 0 0 0
      pair_query2078.permutations pair_query0542.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2078 pair0542
        2078 542 1 1 10 5 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2078 pair_query0542
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 8 42 57
        85 2 10 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3157 ordered_query2871
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 42 8 57
        84 2 20 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3191 ordered_query0593
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0561 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 8 42 47
        84 2 10 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3827 ordered_query2861
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 42 8 47
        85 2 24 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3861 ordered_query0583
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2078_0769 :
    rowColumnCheck integerGrams directData pair2078 769 = true := by
  apply row_decoded_column integerGrams directData pair2078 pair0769
    769 pair_query0769.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair0769
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2078 pair0769
      47 57 12 43 0
      0 0 0 0
      pair_query2078.permutations pair_query0769.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2078 pair0769
        2078 769 1 1 10 6 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2078 pair_query0769
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 12 43 57
        81 2 10 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3161 ordered_query2938
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 43 12 57
        80 2 20 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3192 ordered_query0861
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0561 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 12 43 47
        80 2 10 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3831 ordered_query2928
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 43 12 47
        81 2 24 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3862 ordered_query0851
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2078_0980 :
    rowColumnCheck integerGrams directData pair2078 980 = true := by
  apply row_decoded_column integerGrams directData pair2078 pair0980
    980 pair_query0980.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair0980
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2078 pair0980
      47 57 16 44 0
      0 0 0 0
      pair_query2078.permutations pair_query0980.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2078 pair0980
        2078 980 1 1 10 7 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2078 pair_query0980
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 16 44 57
        19 2 10 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3165 ordered_query3005
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 44 16 57
        18 2 20 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3193 ordered_query1129
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0561 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 16 44 47
        18 2 10 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3835 ordered_query2995
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 44 16 47
        19 2 24 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3863 ordered_query1119
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2078_1310 :
    rowColumnCheck integerGrams directData pair2078 1310 = true := by
  apply row_decoded_column integerGrams directData pair2078 pair1310
    1310 pair_query1310.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair1310
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2078 pair1310
      47 57 23 45 0
      0 0 0 0
      pair_query2078.permutations pair_query1310.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2078 pair1310
        2078 1310 1 1 10 8 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2078 pair_query1310
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 23 45 57
        51 2 10 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3172 ordered_query3072
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 45 23 57
        50 2 20 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3194 ordered_query1598
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0561 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 23 45 47
        50 2 10 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3842 ordered_query3062
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 45 23 47
        51 2 24 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3864 ordered_query1588
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2078_1591 :
    rowColumnCheck integerGrams directData pair2078 1591 = true := by
  apply row_decoded_column integerGrams directData pair2078 pair1591
    1591 pair_query1591.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair1591
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2078 pair1591
      47 57 30 46 0
      0 0 0 0
      pair_query2078.permutations pair_query1591.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2078 pair1591
        2078 1591 1 1 10 9 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2078 pair_query1591
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 30 46 57
        49 2 10 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3179 ordered_query3139
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 46 30 57
        48 2 20 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3195 ordered_query2067
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0561 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 30 46 47
        48 2 10 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3849 ordered_query3129
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 46 30 47
        49 2 24 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3865 ordered_query2057
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2078_2078 :
    rowColumnCheck integerGrams directData pair2078 2078 = true := by
  apply row_decoded_column integerGrams directData pair2078 pair2078
    2078 pair_query2078.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair2078
    23865452385123749400000000000 16 4
    (34602567905933968974342489180 + (38385303990768259414284475080 + (87506126367007252498544280330 + (87506126367007252498544280330 + 38385303990768259414284475080))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2078 pair2078
      47 57 47 57 34602567905933968974342489180
      38385303990768259414284475080 87506126367007252498544280330 87506126367007252498544280330 38385303990768259414284475080
      pair_query2078.permutations pair_query2078.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2078 pair2078
        2078 2078 1 1 10 10 20
        1 1 34602567905933968974342489180 34602567905933968974342489180
        _ _ IntegerQuarticData.holo1 pair_query2078 pair_query2078
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 47 57 57
        0 0 47 57 67
        1 1 38385303990768259414284475080 38385303990768259414284475080 IntegerQuarticData.mixed0
        ordered_query3196 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 57 47 57
        1 1 20 20 40
        1 1 87506126367007252498544280330 87506126367007252498544280330 IntegerQuarticData.mixed1
        ordered_query3206 ordered_query3206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0820 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 47 57 47
        1 1 30 30 40
        1 1 87506126367007252498544280330 87506126367007252498544280330 IntegerQuarticData.mixed1
        ordered_query3866 ordered_query3866
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 47 47
        0 0 57 47 67
        1 1 38385303990768259414284475080 38385303990768259414284475080 IntegerQuarticData.mixed0
        ordered_query3876 ordered_query3196
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3866 (by decide +kernel))
  · exact scalar047_04

theorem coefficient_2078_2098 :
    rowColumnCheck integerGrams directData pair2078 2098 = true := by
  apply row_decoded_column integerGrams directData pair2078 pair2098
    2098 pair_query2098.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair2098
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2078 pair2098
      47 57 48 58 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2078.permutations pair_query2098.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2078 pair2098
        2078 2098 1 1 10 11 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2078 pair_query2098
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 48 58 57
        8 1 8 19 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3197 ordered_query3943
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0339 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 58 48 57
        9 2 20 21 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3207 ordered_query3273
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 48 58 47
        9 2 24 25 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3867 ordered_query3933
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 58 48 47
        8 1 9 18 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3877 ordered_query3263
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0378 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_2078_2117 :
    rowColumnCheck integerGrams directData pair2078 2117 = true := by
  apply row_decoded_column integerGrams directData pair2078 pair2117
    2117 pair_query2117.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair2117
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2078 pair2117
      47 57 49 59 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2078.permutations pair_query2117.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2078 pair2117
        2078 2117 1 1 10 12 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2078 pair_query2117
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 49 59 57
        136 1 8 19 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3198 ordered_query4010
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0339 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 59 49 57
        137 2 20 21 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3208 ordered_query3340
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 49 59 47
        137 2 24 25 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3868 ordered_query4000
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 59 49 47
        136 1 9 18 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3878 ordered_query3330
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0378 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_2078_2135 :
    rowColumnCheck integerGrams directData pair2078 2135 = true := by
  apply row_decoded_column integerGrams directData pair2078 pair2135
    2135 pair_query2135.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair2135
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2078 pair2135
      47 57 50 60 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2078.permutations pair_query2135.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2078 pair2135
        2078 2135 1 1 10 13 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2078 pair_query2135
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 50 60 57
        128 1 8 19 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3199 ordered_query4077
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0339 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 60 50 57
        129 2 20 21 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3209 ordered_query3407
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 50 60 47
        129 2 24 25 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3869 ordered_query4067
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 60 50 47
        128 1 9 18 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3879 ordered_query3397
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0378 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_2078_2152 :
    rowColumnCheck integerGrams directData pair2078 2152 = true := by
  apply row_decoded_column integerGrams directData pair2078 pair2152
    2152 pair_query2152.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair2152
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2078 pair2152
      47 57 51 61 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2078.permutations pair_query2152.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2078 pair2152
        2078 2152 1 1 10 14 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2078 pair_query2152
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 51 61 57
        4 1 8 19 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3200 ordered_query4144
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0339 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 61 51 57
        5 2 20 21 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3210 ordered_query3474
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 51 61 47
        5 2 24 25 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3870 ordered_query4134
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 61 51 47
        4 1 9 18 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3880 ordered_query3464
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0378 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_2078_2168 :
    rowColumnCheck integerGrams directData pair2078 2168 = true := by
  apply row_decoded_column integerGrams directData pair2078 pair2168
    2168 pair_query2168.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair2168
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2078 pair2168
      47 57 52 62 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2078.permutations pair_query2168.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2078 pair2168
        2078 2168 1 1 10 15 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2078 pair_query2168
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 52 62 57
        68 1 8 19 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3201 ordered_query4211
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0339 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 62 52 57
        69 2 20 21 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3211 ordered_query3541
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 52 62 47
        69 2 24 25 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3871 ordered_query4201
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 62 52 47
        68 1 9 18 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3881 ordered_query3531
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0378 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_2078_2183 :
    rowColumnCheck integerGrams directData pair2078 2183 = true := by
  apply row_decoded_column integerGrams directData pair2078 pair2183
    2183 pair_query2183.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair2183
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2078 pair2183
      47 57 53 63 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2078.permutations pair_query2183.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2078 pair2183
        2078 2183 1 1 10 16 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2078 pair_query2183
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 53 63 57
        64 1 8 19 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3202 ordered_query4278
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0339 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 63 53 57
        65 2 20 21 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3212 ordered_query3608
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 53 63 47
        65 2 24 25 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3872 ordered_query4268
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 63 53 47
        64 1 9 18 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3882 ordered_query3598
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0378 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_2078_2197 :
    rowColumnCheck integerGrams directData pair2078 2197 = true := by
  apply row_decoded_column integerGrams directData pair2078 pair2197
    2197 pair_query2197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair2197
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2078 pair2197
      47 57 54 64 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2078.permutations pair_query2197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2078 pair2197
        2078 2197 1 1 10 17 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2078 pair_query2197
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 54 64 57
        2 1 8 19 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3203 ordered_query4345
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0339 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 64 54 57
        3 2 20 21 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3213 ordered_query3675
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 54 64 47
        3 2 24 25 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3873 ordered_query4335
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 64 54 47
        2 1 9 18 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3883 ordered_query3665
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0378 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_2078_2210 :
    rowColumnCheck integerGrams directData pair2078 2210 = true := by
  apply row_decoded_column integerGrams directData pair2078 pair2210
    2210 pair_query2210.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair2210
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2078 pair2210
      47 57 55 65 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2078.permutations pair_query2210.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2078 pair2210
        2078 2210 1 1 10 18 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2078 pair_query2210
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 55 65 57
        34 1 8 19 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3204 ordered_query4412
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0339 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 65 55 57
        35 2 20 21 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3214 ordered_query3742
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 55 65 47
        35 2 24 25 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3874 ordered_query4402
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 65 55 47
        34 1 9 18 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3884 ordered_query3732
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0378 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_2078_2222 :
    rowColumnCheck integerGrams directData pair2078 2222 = true := by
  apply row_decoded_column integerGrams directData pair2078 pair2222
    2222 pair_query2222.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair2222
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2078 pair2222
      47 57 56 66 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2078.permutations pair_query2222.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2078 pair2222
        2078 2222 1 1 10 19 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2078 pair_query2222
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 56 66 57
        32 1 8 19 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3205 ordered_query4479
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0339 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 66 56 57
        33 2 20 21 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3215 ordered_query3809
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 56 66 47
        33 2 24 25 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3875 ordered_query4469
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 66 56 47
        32 1 9 18 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3885 ordered_query3799
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0378 (by decide +kernel))
  · exact scalar065_11

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
