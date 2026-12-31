/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch021
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch021.coefficient_0158_0465
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Ordered002Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.MapsAndSupport020
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.MapsAndSupport021
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.MapsAndSupport022
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0158_0465 :
    rowColumnCheck integerGrams directData pair0158 465 = true := by
  apply row_decoded_column integerGrams directData pair0158 pair0465
    465 pair_query0465.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0158 pair0465
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0158 pair0465
      2 27 7 24 0
      0 0 0 0
      pair_query0158.permutations pair_query0465.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0158 pair0465
        158 465 174 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0158 pair_query0465
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 7 24 27
        12 2 8 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0141 ordered_query1635
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 24 7 27
        162 2 8 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0158 ordered_query0496
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 7 24 2
        162 2 11 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1816 ordered_query1610
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 24 7 2
        12 2 12 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1833 ordered_query0471
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0158_0644 :
    rowColumnCheck integerGrams directData pair0158 644 = true := by
  apply row_decoded_column integerGrams directData pair0158 pair0644
    644 pair_query0644.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0158 pair0644
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0158 pair0644
      2 27 10 29 0
      0 0 0 0
      pair_query0158.permutations pair_query0644.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0158 pair0644
        158 644 174 3 0 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0158 pair_query0644
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 10 29 27
        68 1 2 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0144 ordered_query1970
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 29 10 27
        234 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0163 ordered_query0697
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 10 29 2
        234 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1819 ordered_query1945
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 29 10 2
        68 1 25 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1838 ordered_query0672
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1012 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0158_0861 :
    rowColumnCheck integerGrams directData pair0158 861 = true := by
  apply row_decoded_column integerGrams directData pair0158 pair0861
    861 pair_query0861.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0158 pair0861
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0158 pair0861
      2 27 14 28 0
      0 0 0 0
      pair_query0158.permutations pair_query0861.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0158 pair0861
        158 861 174 3 0 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0158 pair_query0861
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 14 28 27
        64 1 2 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0148 ordered_query1903
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 28 14 27
        238 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0162 ordered_query0965
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 14 28 2
        238 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1823 ordered_query1878
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 28 14 2
        64 1 35 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1837 ordered_query0940
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1412 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0158_1069 :
    rowColumnCheck integerGrams directData pair0158 1069 = true := by
  apply row_decoded_column integerGrams directData pair0158 pair1069
    1069 pair_query1069.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0158 pair1069
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0158 pair1069
      2 27 18 34 0
      0 0 0 0
      pair_query0158.permutations pair_query1069.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0158 pair1069
        158 1069 174 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0158 pair_query1069
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 34 27
        2 1 2 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query2305
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 34 18 27
        172 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0168 ordered_query1233
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 18 34 2
        172 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1827 ordered_query2280
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 34 18 2
        2 1 24 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1843 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0972 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0158_1162 :
    rowColumnCheck integerGrams directData pair0158 1162 = true := by
  apply row_decoded_column integerGrams directData pair0158 pair1162
    1162 pair_query1162.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0158 pair1162
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0158 pair1162
      2 27 20 32 0
      0 0 0 0
      pair_query0158.permutations pair_query1162.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0158 pair1162
        158 1162 174 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0158 pair_query1162
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 20 32 27
        142 3 0 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0154 ordered_query2171
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 20 27
        32 1 2 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query1367
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 20 32 2
        32 1 24 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1829 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0972 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 32 20 2
        142 3 15 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1841 ordered_query1342
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0159_0159 :
    rowColumnCheck integerGrams directData pair0159 159 = true := by
  apply row_decoded_column integerGrams directData pair0159 pair0159
    159 pair_query0159.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0159 pair0159
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0159 pair0159
      2 28 2 28 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0159.permutations pair_query0159.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0159 pair0159
        159 159 238 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0159 pair_query0159
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 28 28
        0 0 2 28 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query1904
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 28 2 28
        238 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0162 ordered_query0162
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 2 28 2
        238 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1878 ordered_query1878
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 28 2 2
        0 0 28 2 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1904 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1878 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0159_0410 :
    rowColumnCheck integerGrams directData pair0159 410 = true := by
  apply row_decoded_column integerGrams directData pair0159 pair0410
    410 pair_query0410.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0159 pair0410
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0159 pair0410
      2 28 6 29 0
      0 0 0 0
      pair_query0159.permutations pair_query0410.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0159 pair0410
        159 410 238 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0159 pair_query0410
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 6 29 28
        4 1 2 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0140 ordered_query1971
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 29 6 28
        234 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0163 ordered_query0430
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 6 29 2
        234 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1882 ordered_query1945
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 29 6 2
        4 1 25 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1905 ordered_query0404
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1012 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0159_0525 :
    rowColumnCheck integerGrams directData pair0159 525 = true := by
  apply row_decoded_column integerGrams directData pair0159 pair0525
    525 pair_query0525.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0159 pair0525
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0159 pair0525
      2 28 8 25 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0159.permutations pair_query0525.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0159 pair0525
        159 525 238 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0159 pair_query0525
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 8 25 28
        204 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0142 ordered_query1703
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 8 28
        34 1 2 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query0564
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 8 25 2
        34 1 15 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1884 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0612 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 25 8 2
        204 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1901 ordered_query0538
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0159_0584 :
    rowColumnCheck integerGrams directData pair0159 584 = true := by
  apply row_decoded_column integerGrams directData pair0159 pair0584
    584 pair_query0584.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0159 pair0584
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0159 pair0584
      2 28 9 26 0
      0 0 0 0
      pair_query0159.permutations pair_query0584.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0159 pair0584
        159 584 238 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0159 pair_query0584
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 9 26 28
        196 2 8 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0143 ordered_query1770
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 26 9 28
        42 2 8 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0160 ordered_query0631
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 9 26 2
        42 2 12 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1885 ordered_query1744
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 26 9 2
        196 2 12 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1902 ordered_query0605
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0159_0638 :
    rowColumnCheck integerGrams directData pair0159 638 = true := by
  apply row_decoded_column integerGrams directData pair0159 pair0638
    638 pair_query0638.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0159 pair0638
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0159 pair0638
      2 28 10 23 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0159.permutations pair_query0638.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0159 pair0638
        159 638 238 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0159 pair_query0638
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 10 23 28
        68 1 2 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0144 ordered_query1569
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 23 10 28
        170 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0157 ordered_query0698
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 10 23 2
        170 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1886 ordered_query1543
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 23 10 2
        68 1 15 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1899 ordered_query0672
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0612 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0159_0695 :
    rowColumnCheck integerGrams directData pair0159 695 = true := by
  apply row_decoded_column integerGrams directData pair0159 pair0695
    695 pair_query0695.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0159 pair0695
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0159 pair0695
      2 28 11 24 0
      0 0 0 0
      pair_query0159.permutations pair_query0695.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0159 pair0695
        159 695 238 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0159 pair_query0695
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 11 24 28
        76 2 8 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0145 ordered_query1636
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 24 11 28
        162 2 8 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0158 ordered_query0765
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 11 24 2
        162 2 12 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1887 ordered_query1610
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 24 11 2
        76 2 12 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1900 ordered_query0739
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0159_0860 :
    rowColumnCheck integerGrams directData pair0159 860 = true := by
  apply row_decoded_column integerGrams directData pair0159 pair0860
    860 pair_query0860.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0159 pair0860
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0159 pair0860
      2 28 14 27 0
      0 0 0 0
      pair_query0159.permutations pair_query0860.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0159 pair0860
        159 860 238 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0159 pair_query0860
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 14 27 28
        64 1 2 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0148 ordered_query1837
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 27 14 28
        174 3 0 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0161 ordered_query0966
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 14 27 2
        174 3 12 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1890 ordered_query1811
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 27 14 2
        64 1 25 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1903 ordered_query0940
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1012 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0159_1070 :
    rowColumnCheck integerGrams directData pair0159 1070 = true := by
  apply row_decoded_column integerGrams directData pair0159 pair1070
    1070 pair_query1070.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0159 pair1070
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0159 pair1070
      2 28 18 35 0
      0 0 0 0
      pair_query0159.permutations pair_query1070.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0159 pair1070
        159 1070 238 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0159 pair_query1070
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 35 28
        2 1 2 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query2373
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 35 18 28
        236 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0169 ordered_query1234
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 18 35 2
        236 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1894 ordered_query2347
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 35 18 2
        2 1 25 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1911 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1012 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0159_1208 :
    rowColumnCheck integerGrams directData pair0159 1208 = true := by
  apply row_decoded_column integerGrams directData pair0159 pair1208
    1208 pair_query1208.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0159 pair1208
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0159 pair1208
      2 28 21 32 0
      0 0 0 0
      pair_query0159.permutations pair_query1208.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0159 pair1208
        159 1208 238 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0159 pair_query1208
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 21 32 28
        206 3 0 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0155 ordered_query2172
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 21 28
        32 1 2 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query1435
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 21 32 2
        32 1 25 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1897 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 32 21 2
        206 3 15 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1908 ordered_query1409
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0160_0160 :
    rowColumnCheck integerGrams directData pair0160 160 = true := by
  apply row_decoded_column integerGrams directData pair0160 pair0160
    160 pair_query0160.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0160 pair0160
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0160 pair0160
      2 29 2 29 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0160.permutations pair_query0160.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0160 pair0160
        160 160 234 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0160 pair_query0160
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 29 29
        0 0 2 29 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query1972
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 29 2 29
        234 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0163 ordered_query0163
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 2 29 2
        234 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1945 ordered_query1945
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 29 2 2
        0 0 29 2 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1972 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1945 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0160_0409 :
    rowColumnCheck integerGrams directData pair0160 409 = true := by
  apply row_decoded_column integerGrams directData pair0160 pair0409
    409 pair_query0409.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0160 pair0409
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0160 pair0409
      2 29 6 28 0
      0 0 0 0
      pair_query0160.permutations pair_query0409.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0160 pair0409
        160 409 234 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0160 pair_query0409
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 6 28 29
        4 1 2 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0140 ordered_query1905
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 28 6 29
        238 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0162 ordered_query0431
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 6 28 2
        238 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1949 ordered_query1878
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 28 6 2
        4 1 35 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1971 ordered_query0404
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1412 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0160_0642 :
    rowColumnCheck integerGrams directData pair0160 642 = true := by
  apply row_decoded_column integerGrams directData pair0160 pair0642
    642 pair_query0642.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0160 pair0642
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0160 pair0642
      2 29 10 27 0
      0 0 0 0
      pair_query0160.permutations pair_query0642.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0160 pair0642
        160 642 234 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0160 pair_query0642
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 10 27 29
        68 1 2 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0144 ordered_query1838
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 27 10 29
        174 3 0 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0161 ordered_query0699
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 10 27 2
        174 3 13 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1953 ordered_query1811
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 27 10 2
        68 1 35 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1970 ordered_query0672
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1412 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0160_0751 :
    rowColumnCheck integerGrams directData pair0160 751 = true := by
  apply row_decoded_column integerGrams directData pair0160 pair0751
    751 pair_query0751.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0160 pair0751
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0160 pair0751
      2 29 12 25 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0160.permutations pair_query0751.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0160 pair0751
        160 751 234 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0160 pair_query0751
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 12 25 29
        200 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0146 ordered_query1704
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 12 29
        34 1 2 6 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query0833
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 12 25 2
        34 1 16 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1955 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0652 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 25 12 2
        200 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1968 ordered_query0806
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0160_0806 :
    rowColumnCheck integerGrams directData pair0160 806 = true := by
  apply row_decoded_column integerGrams directData pair0160 pair0806
    806 pair_query0806.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0160 pair0806
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0160 pair0806
      2 29 13 26 0
      0 0 0 0
      pair_query0160.permutations pair_query0806.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0160 pair0806
        160 806 234 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0160 pair_query0806
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 13 26 29
        192 2 8 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0147 ordered_query1771
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 26 13 29
        42 2 8 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0160 ordered_query0900
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 13 26 2
        42 2 13 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1956 ordered_query1744
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 26 13 2
        192 2 12 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1969 ordered_query0873
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
