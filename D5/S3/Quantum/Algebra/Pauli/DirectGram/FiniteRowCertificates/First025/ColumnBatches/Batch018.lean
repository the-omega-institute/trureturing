/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First025/ColumnBatches/Batch018
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First025/ColumnBatches/Batch018.coefficient_1405_1865
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Entries025Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Entries025Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.MapsAndSupport040
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1405_1865 :
    rowColumnCheck integerGrams directData pair1405 1865 = true := by
  apply row_decoded_column integerGrams directData pair1405 pair1865
    1865 pair_query1865.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1405 pair1865
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1405 pair1865
      25 55 38 60 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1405.permutations pair_query1865.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1405 pair1865
        1405 1865 153 2 6 12 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1405 pair_query1865
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 38 60 55
        163 3 3 16 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1713 ordered_query4075
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 60 38 55
        58 3 3 16 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1735 ordered_query2601
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 38 60 25
        58 3 15 10 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3723 ordered_query4045
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 60 38 25
        163 3 15 10 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3745 ordered_query2571
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0280 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1405_1890 :
    rowColumnCheck integerGrams directData pair1405 1890 = true := by
  apply row_decoded_column integerGrams directData pair1405 pair1890
    1890 pair_query1890.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1405 pair1890
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1405 pair1890
      25 55 39 57 0
      0 0 0 0
      pair_query1405.permutations pair_query1890.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1405 pair1890
        1405 1890 153 2 6 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1405 pair_query1890
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 39 57 55
        35 2 3 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1714 ordered_query3874
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 57 39 55
        186 3 2 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1732 ordered_query2668
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 39 57 25
        186 3 15 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3724 ordered_query3844
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 57 39 25
        35 2 21 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3742 ordered_query2638
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0600 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1405_1918 :
    rowColumnCheck integerGrams directData pair1405 1918 = true := by
  apply row_decoded_column integerGrams directData pair1405 pair1918
    1918 pair_query1918.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1405 pair1918
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1405 pair1918
      25 55 40 58 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1405.permutations pair_query1918.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1405 pair1918
        1405 1918 153 2 6 13 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1405 pair_query1918
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 40 58 55
        43 3 3 16 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1715 ordered_query3941
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 58 40 55
        178 3 3 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1733 ordered_query2735
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 40 58 25
        178 3 15 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3725 ordered_query3911
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 58 40 25
        43 3 15 10 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3743 ordered_query2705
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0280 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1406_0185 :
    rowColumnCheck integerGrams directData pair1406 185 = true := by
  apply row_decoded_column integerGrams directData pair1406 pair0185
    185 pair_query0185.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1406 pair0185
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1406 pair0185
      25 56 2 54 0
      0 0 0 0
      pair_query1406.permutations pair_query0185.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1406 pair0185
        1406 185 155 3 5 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1406 pair_query0185
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 2 54 56
        34 1 12 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1677 ordered_query3674
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0508 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 54 2 56
        185 3 5 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1729 ordered_query0190
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 2 54 25
        185 3 11 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3754 ordered_query3643
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 54 2 25
        34 1 38 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3806 ordered_query0159
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1522 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1406_0985 :
    rowColumnCheck integerGrams directData pair1406 985 = true := by
  apply row_decoded_column integerGrams directData pair1406 pair0985
    985 pair_query0985.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1406 pair0985
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1406 pair0985
      25 56 16 49 0
      0 0 0 0
      pair_query1406.permutations pair_query0985.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1406 pair0985
        1406 985 155 3 5 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1406 pair_query0985
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 16 49 56
        168 2 21 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1691 ordered_query3339
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0594 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 49 16 56
        51 2 3 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1724 ordered_query1128
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 16 49 25
        51 2 19 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3768 ordered_query3308
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0544 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 49 16 25
        168 2 15 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3801 ordered_query1097
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0444 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1406_1036 :
    rowColumnCheck integerGrams directData pair1406 1036 = true := by
  apply row_decoded_column integerGrams directData pair1406 pair1036
    1036 pair_query1036.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1406 pair1036
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1406 pair1036
      25 56 17 50 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1406.permutations pair_query1036.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1406 pair1036
        1406 1036 155 3 5 3 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1406 pair_query1036
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 17 50 56
        160 2 22 6 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1692 ordered_query3406
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0622 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 50 17 56
        59 3 3 5 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1725 ordered_query1195
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 17 50 25
        59 3 13 10 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3769 ordered_query3375
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 50 17 25
        160 2 15 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3802 ordered_query1164
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0447 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1406_1082 :
    rowColumnCheck integerGrams directData pair1406 1082 = true := by
  apply row_decoded_column integerGrams directData pair1406 pair1082
    1082 pair_query1082.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1406 pair1082
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1406 pair1082
      25 56 18 47 0
      0 0 0 0
      pair_query1406.permutations pair_query1082.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1406 pair1082
        1406 1082 155 3 5 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1406 pair_query1082
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 18 47 56
        32 1 22 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1693 ordered_query3205
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0888 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 47 18 56
        187 3 2 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1722 ordered_query1262
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 18 47 25
        187 3 13 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3770 ordered_query3174
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 47 18 25
        32 1 18 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3799 ordered_query1231
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0752 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1406_1131 :
    rowColumnCheck integerGrams directData pair1406 1131 = true := by
  apply row_decoded_column integerGrams directData pair1406 pair1131
    1131 pair_query1131.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1406 pair1131
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1406 pair1131
      25 56 19 48 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1406.permutations pair_query1131.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1406 pair1131
        1406 1131 155 3 5 4 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1406 pair_query1131
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 19 48 56
        40 2 22 6 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1694 ordered_query3272
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0622 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 48 19 56
        179 3 3 5 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1723 ordered_query1329
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 19 48 25
        179 3 13 10 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3771 ordered_query3241
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 48 19 25
        40 2 15 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3800 ordered_query1298
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0447 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1406_1406 :
    rowColumnCheck integerGrams directData pair1406 1406 = true := by
  apply row_decoded_column integerGrams directData pair1406 pair1406
    1406 pair_query1406.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1406 pair1406
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1406 pair1406
      25 56 25 56 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1406.permutations pair_query1406.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1406 pair1406
        1406 1406 155 3 5 5 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1406 pair_query1406
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 25 56 56
        0 0 25 56 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1700 ordered_query3808
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1731 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 56 25 56
        155 3 5 5 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1731 ordered_query1731
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 25 56 25
        155 3 13 13 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3777 ordered_query3777
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 56 25 25
        0 0 56 25 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3808 ordered_query1700
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3777 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1406_1671 :
    rowColumnCheck integerGrams directData pair1406 1671 = true := by
  apply row_decoded_column integerGrams directData pair1406 pair1671
    1671 pair_query1671.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1406 pair1671
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1406 pair1671
      25 56 32 55 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1406.permutations pair_query1671.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1406 pair1671
        1406 1671 155 3 5 6 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1406 pair_query1671
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 32 55 56
        2 1 22 28 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1707 ordered_query3741
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0908 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 55 32 56
        153 2 6 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1730 ordered_query2200
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 32 55 25
        153 2 16 15 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3784 ordered_query3710
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0463 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 55 32 25
        2 1 38 32 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3807 ordered_query2169
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1552 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1406_1897 :
    rowColumnCheck integerGrams directData pair1406 1897 = true := by
  apply row_decoded_column integerGrams directData pair1406 pair1897
    1897 pair_query1897.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1406 pair1897
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1406 pair1897
      25 56 39 64 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1406.permutations pair_query1897.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1406 pair1897
        1406 1897 155 3 5 7 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1406 pair_query1897
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 39 64 56
        35 2 3 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1714 ordered_query4344
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 64 39 56
        184 3 5 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1739 ordered_query2669
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 39 64 25
        184 3 15 13 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3791 ordered_query4313
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 64 39 25
        35 2 23 12 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3816 ordered_query2638
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0656 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1406_2017 :
    rowColumnCheck integerGrams directData pair1406 2017 = true := by
  apply row_decoded_column integerGrams directData pair1406 pair2017
    2017 pair_query2017.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1406 pair2017
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1406 pair2017
      25 56 44 59 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1406.permutations pair_query2017.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1406 pair2017
        1406 2017 155 3 5 8 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1406 pair_query2017
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 44 59 56
        169 3 5 16 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1719 ordered_query4009
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 59 44 56
        50 2 3 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1734 ordered_query3004
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 44 59 25
        50 2 23 12 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3796 ordered_query3978
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0656 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 59 44 25
        169 3 15 13 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3811 ordered_query2973
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0283 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1407_0196 :
    rowColumnCheck integerGrams directData pair1407 196 = true := by
  apply row_decoded_column integerGrams directData pair1407 pair0196
    196 pair_query0196.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1407 pair0196
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1407 pair0196
      25 57 2 65 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1407.permutations pair_query0196.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1407 pair0196
        1407 196 186 3 2 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1407 pair_query0196
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 2 65 57
        34 1 12 19 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1677 ordered_query4412
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 65 2 57
        152 2 6 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1740 ordered_query0191
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 2 65 25
        152 2 10 15 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3821 ordered_query4380
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 65 2 25
        34 1 9 2 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3884 ordered_query0159
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0362 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1407_1101 :
    rowColumnCheck integerGrams directData pair1407 1101 = true := by
  apply row_decoded_column integerGrams directData pair1407 pair1101
    1101 pair_query1101.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1407 pair1101
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1407 pair1101
      25 57 18 66 0
      0 0 0 0
      pair_query1407.permutations pair_query1101.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1407 pair1101
        1407 1101 186 3 2 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1407 pair_query1101
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 18 66 57
        32 1 22 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1693 ordered_query4479
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0899 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 66 18 57
        154 3 5 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1741 ordered_query1263
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 18 66 25
        154 3 7 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3837 ordered_query4447
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 66 18 25
        32 1 9 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3885 ordered_query1231
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0392 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1407_1324 :
    rowColumnCheck integerGrams directData pair1407 1324 = true := by
  apply row_decoded_column integerGrams directData pair1407 pair1324
    1324 pair_query1324.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1407 pair1324
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1407 pair1324
      25 57 23 59 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1407.permutations pair_query1324.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1407 pair1324
        1407 1324 186 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1407 pair_query1324
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 23 59 57
        136 1 15 19 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1698 ordered_query4010
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0619 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 59 23 57
        50 2 3 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1734 ordered_query1598
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 23 59 25
        50 2 10 12 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3842 ordered_query3978
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 59 23 25
        136 1 9 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3878 ordered_query1566
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0365 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1407_1368 :
    rowColumnCheck integerGrams directData pair1407 1368 = true := by
  apply row_decoded_column integerGrams directData pair1407 pair1368
    1368 pair_query1368.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1407 pair1368
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1407 pair1368
      25 57 24 60 0
      0 0 0 0
      pair_query1407.permutations pair_query1368.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1407 pair1368
        1407 1368 186 3 2 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1407 pair_query1368
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 24 60 57
        128 1 25 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1699 ordered_query4077
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 60 24 57
        58 3 3 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1735 ordered_query1665
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 24 60 25
        58 3 7 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3843 ordered_query4045
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 60 24 25
        128 1 9 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3879 ordered_query1633
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0395 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1407_1407 :
    rowColumnCheck integerGrams directData pair1407 1407 = true := by
  apply row_decoded_column integerGrams directData pair1407 pair1407
    1407 pair_query1407.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1407 pair1407
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1407 pair1407
      25 57 25 57 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query1407.permutations pair_query1407.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1407 pair1407
        1407 1407 186 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1407 pair_query1407
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 25 57 57
        0 0 25 57 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1700 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1732 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 57 25 57
        186 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1732 ordered_query1732
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 25 57 25
        186 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query3844 ordered_query3844
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 25 25
        0 0 57 25 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3876 ordered_query1700
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3844 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_1407_1449 :
    rowColumnCheck integerGrams directData pair1407 1449 = true := by
  apply row_decoded_column integerGrams directData pair1407 pair1449
    1449 pair_query1449.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1407 pair1449
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1407 pair1449
      25 57 26 58 0
      0 0 0 0
      pair_query1407.permutations pair_query1449.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1407 pair1449
        1407 1449 186 3 2 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1407 pair_query1449
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 26 58 57
        8 1 25 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1701 ordered_query3943
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 58 26 57
        178 3 3 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1733 ordered_query1799
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 26 58 25
        178 3 7 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3845 ordered_query3911
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 58 26 25
        8 1 9 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3877 ordered_query1767
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0395 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1407_1680 :
    rowColumnCheck integerGrams directData pair1407 1680 = true := by
  apply row_decoded_column integerGrams directData pair1407 pair1680
    1680 pair_query1680.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1407 pair1680
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1407 pair1680
      25 57 32 64 0
      0 0 0 0
      pair_query1407.permutations pair_query1680.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1407 pair1680
        1407 1680 186 3 2 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1407 pair_query1680
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 32 64 57
        2 1 22 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1707 ordered_query4345
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0899 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 64 32 57
        184 3 5 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1739 ordered_query2201
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 32 64 25
        184 3 7 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3851 ordered_query4313
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 64 32 25
        2 1 9 32 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3883 ordered_query2169
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0392 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
