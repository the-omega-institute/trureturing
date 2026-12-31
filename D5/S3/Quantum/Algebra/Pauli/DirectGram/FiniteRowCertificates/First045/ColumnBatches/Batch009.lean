/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First045/ColumnBatches/Batch009
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First045/ColumnBatches/Batch009.coefficient_2036_2056
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Entries045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Entries046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2036_2056 :
    rowColumnCheck integerGrams directData pair2036 2056 = true := by
  apply row_decoded_column integerGrams directData pair2036 pair2056
    2056 pair_query2056.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2036 pair2056
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2036 pair2056
      45 56 46 55 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query2036.permutations pair_query2056.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2036 pair2056
        2036 2056 18 2 13 12 14
        (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query2036 pair_query2056
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 46 55 56
        2 1 27 28 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3061 ordered_query3741
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 46 56
        16 1 38 39 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3070 ordered_query3138
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 46 55 45
        16 1 29 28 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3798 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 55 46 45
        2 1 38 37 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3807 ordered_query3127
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1557 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_2037_0055 :
    rowColumnCheck integerGrams directData pair2037 55 = true := by
  apply row_decoded_column integerGrams directData pair2037 pair0055
    55 pair_query0055.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2037 pair0055
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2037 pair0055
      45 57 0 55 0
      0 0 0 0
      pair_query2037.permutations pair_query0055.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2037 pair0055
        2037 55 51 2 11 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2037 pair_query0055
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 0 55 57
        35 2 17 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3015 ordered_query3742
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 0 57
        16 1 38 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3070 ordered_query0057
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1520 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 0 55 45
        16 1 10 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3819 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0428 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 55 0 45
        35 2 24 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3874 ordered_query0045
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2037_0992 :
    rowColumnCheck integerGrams directData pair2037 992 = true := by
  apply row_decoded_column integerGrams directData pair2037 pair0992
    992 pair_query0992.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2037 pair0992
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2037 pair0992
      45 57 16 56 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query2037.permutations pair_query0992.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2037 pair0992
        2037 992 51 2 11 8 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query2037 pair_query0992
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 16 56 57
        33 2 18 21 28
        (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3031 ordered_query3809
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 56 16 57
        18 2 26 1 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3071 ordered_query1129
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 16 56 45
        18 2 10 23 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3835 ordered_query3797
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 56 16 45
        33 2 24 9 28
        1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query3875 ordered_query1117
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_2037_1312 :
    rowColumnCheck integerGrams directData pair2037 1312 = true := by
  apply row_decoded_column integerGrams directData pair2037 pair1312
    1312 pair_query1312.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2037 pair1312
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2037 pair1312
      45 57 23 47 0
      0 0 0 0
      pair_query2037.permutations pair_query1312.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2037 pair1312
        2037 1312 51 2 11 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2037 pair_query1312
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 47 57
        1 1 18 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3038 ordered_query3206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0740 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 47 23 57
        50 2 25 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3062 ordered_query1598
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 23 47 45
        50 2 10 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3842 ordered_query3194
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 47 23 45
        1 1 30 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3866 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1208 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2037_1356 :
    rowColumnCheck integerGrams directData pair2037 1356 = true := by
  apply row_decoded_column integerGrams directData pair2037 pair1356
    1356 pair_query1356.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2037 pair1356
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2037 pair1356
      45 57 24 48 0
      0 0 0 0
      pair_query2037.permutations pair_query1356.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2037 pair1356
        2037 1356 51 2 11 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2037 pair_query1356
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 24 48 57
        9 2 15 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3039 ordered_query3273
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 48 24 57
        58 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3063 ordered_query1665
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 24 48 45
        58 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3843 ordered_query3261
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 48 24 45
        9 2 24 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3867 ordered_query1653
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2037_1399 :
    rowColumnCheck integerGrams directData pair2037 1399 = true := by
  apply row_decoded_column integerGrams directData pair2037 pair1399
    1399 pair_query1399.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2037 pair1399
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2037 pair1399
      45 57 25 49 0
      0 0 0 0
      pair_query2037.permutations pair_query1399.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2037 pair1399
        2037 1399 51 2 11 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2037 pair_query1399
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 25 49 57
        137 2 15 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3040 ordered_query3340
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 49 25 57
        186 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3064 ordered_query1732
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 25 49 45
        186 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3844 ordered_query3328
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 49 25 45
        137 2 24 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3868 ordered_query1720
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2037_1441 :
    rowColumnCheck integerGrams directData pair2037 1441 = true := by
  apply row_decoded_column integerGrams directData pair2037 pair1441
    1441 pair_query1441.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2037 pair1441
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2037 pair1441
      45 57 26 50 0
      0 0 0 0
      pair_query2037.permutations pair_query1441.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2037 pair1441
        2037 1441 51 2 11 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2037 pair_query1441
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 26 50 57
        129 2 15 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3041 ordered_query3407
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 50 26 57
        178 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3065 ordered_query1799
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 26 50 45
        178 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3845 ordered_query3395
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 50 26 45
        129 2 24 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3869 ordered_query1787
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2037_1482 :
    rowColumnCheck integerGrams directData pair2037 1482 = true := by
  apply row_decoded_column integerGrams directData pair2037 pair1482
    1482 pair_query1482.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2037 pair1482
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2037 pair1482
      45 57 27 51 0
      0 0 0 0
      pair_query2037.permutations pair_query1482.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2037 pair1482
        2037 1482 51 2 11 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2037 pair_query1482
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 27 51 57
        5 2 15 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3042 ordered_query3474
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 51 27 57
        54 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3066 ordered_query1866
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 27 51 45
        54 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3846 ordered_query3462
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 51 27 45
        5 2 24 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3870 ordered_query1854
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2037_1522 :
    rowColumnCheck integerGrams directData pair2037 1522 = true := by
  apply row_decoded_column integerGrams directData pair2037 pair1522
    1522 pair_query1522.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2037 pair1522
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2037 pair1522
      45 57 28 52 0
      0 0 0 0
      pair_query2037.permutations pair_query1522.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2037 pair1522
        2037 1522 51 2 11 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2037 pair_query1522
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 28 52 57
        69 2 15 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3043 ordered_query3541
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 52 28 57
        118 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3067 ordered_query1933
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 28 52 45
        118 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3847 ordered_query3529
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 52 28 45
        69 2 24 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3871 ordered_query1921
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2037_1561 :
    rowColumnCheck integerGrams directData pair2037 1561 = true := by
  apply row_decoded_column integerGrams directData pair2037 pair1561
    1561 pair_query1561.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2037 pair1561
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2037 pair1561
      45 57 29 53 0
      0 0 0 0
      pair_query2037.permutations pair_query1561.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2037 pair1561
        2037 1561 51 2 11 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2037 pair_query1561
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 29 53 57
        65 2 15 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3044 ordered_query3608
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 53 29 57
        114 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3068 ordered_query2000
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 29 53 45
        114 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3848 ordered_query3596
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 53 29 45
        65 2 24 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3872 ordered_query1988
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2037_1599 :
    rowColumnCheck integerGrams directData pair2037 1599 = true := by
  apply row_decoded_column integerGrams directData pair2037 pair1599
    1599 pair_query1599.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2037 pair1599
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2037 pair1599
      45 57 30 54 (-181455657647865285794310501300)
      34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165
      pair_query2037.permutations pair_query1599.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2037 pair1599
        2037 1599 51 2 11 9 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query2037 pair_query1599
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 30 54 57
        3 2 18 21 28
        1 1 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3045 ordered_query3675
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 54 30 57
        48 2 26 1 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3069 ordered_query2067
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 30 54 45
        48 2 10 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3849 ordered_query3663
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 54 30 45
        3 2 24 9 28
        1 1 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query3873 ordered_query2055
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
  · exact scalar056_08

theorem coefficient_2037_1841 :
    rowColumnCheck integerGrams directData pair2037 1841 = true := by
  apply row_decoded_column integerGrams directData pair2037 pair1841
    1841 pair_query1841.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2037 pair1841
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2037 pair1841
      45 57 37 65 (-184442809528552495319483134050)
      56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365
      pair_query2037.permutations pair_query1841.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2037 pair1841
        2037 1841 51 2 11 10 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query2037 pair_query1841
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 37 65 57
        34 1 17 19 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3052 ordered_query4412
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 37 57
        17 1 28 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3080 ordered_query2536
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 37 65 45
        17 1 30 38 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3856 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 65 37 45
        34 1 9 7 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query3884 ordered_query2524
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0367 (by decide +kernel))
  · exact scalar056_09

theorem coefficient_2037_2024 :
    rowColumnCheck integerGrams directData pair2037 2024 = true := by
  apply row_decoded_column integerGrams directData pair2037 pair2024
    2024 pair_query2024.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2037 pair2024
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2037 pair2024
      45 57 44 66 0
      0 0 0 0
      pair_query2037.permutations pair_query2024.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2037 pair2024
        2037 2024 51 2 11 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2037 pair_query2024
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 44 66 57
        32 1 27 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3059 ordered_query4479
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 66 44 57
        19 2 22 21 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3081 ordered_query3005
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 44 66 45
        19 2 24 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3863 ordered_query4467
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 66 44 45
        32 1 9 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3885 ordered_query2993
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0397 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2037_2037 :
    rowColumnCheck integerGrams directData pair2037 2037 = true := by
  apply row_decoded_column integerGrams directData pair2037 pair2037
    2037 pair_query2037.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2037 pair2037
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2037 pair2037
      45 57 45 57 189990869593946265238772052675
      (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980)
      pair_query2037.permutations pair_query2037.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2037 pair2037
        2037 2037 51 2 11 11 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query2037 pair_query2037
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 57 57
        0 0 45 57 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3060 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 57 45 57
        51 2 21 21 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3072 ordered_query3072
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 45 57 45
        51 2 24 24 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query3864 ordered_query3864
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0696 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 45 45
        0 0 57 45 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3876 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3864 (by decide +kernel))
  · exact scalar056_14

theorem coefficient_2037_2065 :
    rowColumnCheck integerGrams directData pair2037 2065 = true := by
  apply row_decoded_column integerGrams directData pair2037 pair2065
    2065 pair_query2065.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2037 pair2065
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2037 pair2065
      45 57 46 64 0
      0 0 0 0
      pair_query2037.permutations pair_query2065.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2037 pair2065
        2037 2065 51 2 11 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2037 pair_query2065
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 46 64 57
        2 1 27 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3061 ordered_query4345
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 64 46 57
        49 2 22 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3079 ordered_query3139
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 46 64 45
        49 2 24 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3865 ordered_query4333
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 64 46 45
        2 1 9 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3883 ordered_query3127
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0397 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2038_0121 :
    rowColumnCheck integerGrams directData pair2038 121 = true := by
  apply row_decoded_column integerGrams directData pair2038 pair0121
    121 pair_query0121.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2038 pair0121
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2038 pair0121
      45 58 1 55 0
      0 0 0 0
      pair_query2038.permutations pair_query0121.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2038 pair0121
        2038 121 59 3 8 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2038 pair_query0121
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 1 55 58
        43 3 11 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3016 ordered_query3743
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 1 58
        16 1 38 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3070 ordered_query0125
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1521 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 1 55 45
        16 1 11 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3887 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0468 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 55 1 45
        43 3 16 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3941 ordered_query0112
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2038_1042 :
    rowColumnCheck integerGrams directData pair2038 1042 = true := by
  apply row_decoded_column integerGrams directData pair2038 pair1042
    1042 pair_query1042.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2038 pair1042
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2038 pair1042
      45 58 17 56 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2038.permutations pair_query1042.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2038 pair1042
        2038 1042 59 3 8 5 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2038 pair_query1042
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 17 56 58
        41 3 12 15 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3032 ordered_query3810
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 56 17 58
        18 2 26 2 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3071 ordered_query1197
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0730 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 17 56 45
        18 2 11 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3903 ordered_query3797
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0331 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 56 17 45
        41 3 16 6 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3942 ordered_query1184
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2038_1313 :
    rowColumnCheck integerGrams directData pair2038 1313 = true := by
  apply row_decoded_column integerGrams directData pair2038 pair1313
    1313 pair_query1313.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2038 pair1313
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2038 pair1313
      45 58 23 48 0
      0 0 0 0
      pair_query2038.permutations pair_query1313.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2038 pair1313
        2038 1313 59 3 8 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2038 pair_query1313
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 48 58
        1 1 18 21 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3038 ordered_query3274
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0741 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 48 23 58
        58 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3063 ordered_query1599
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 23 48 45
        58 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3909 ordered_query3261
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 48 23 45
        1 1 31 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3934 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1248 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2038_1355 :
    rowColumnCheck integerGrams directData pair2038 1355 = true := by
  apply row_decoded_column integerGrams directData pair2038 pair1355
    1355 pair_query1355.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2038 pair1355
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2038 pair1355
      45 58 24 47 0
      0 0 0 0
      pair_query2038.permutations pair_query1355.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2038 pair1355
        2038 1355 59 3 8 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2038 pair_query1355
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 24 47 58
        9 2 15 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3039 ordered_query3207
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0440 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 47 24 58
        50 2 25 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3062 ordered_query1666
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0702 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 24 47 45
        50 2 11 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3910 ordered_query3194
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0328 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 47 24 45
        9 2 25 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3933 ordered_query1653
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0706 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
