/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch022
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch022.coefficient_0536_0963
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.MapsAndSupport053
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0536_0963 :
    rowColumnCheck integerGrams directData pair0536 963 = true := by
  apply row_decoded_column integerGrams directData pair0536 pair0963
    963 pair_query0963.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0536 pair0963
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0536 pair0963
      8 36 16 27 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0536.permutations pair_query0963.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0536 pair0963
        536 963 36 2 8 11 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0536 pair_query0963
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 16 27 36
        70 2 1 22 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0552 ordered_query1845
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 27 16 36
        98 2 8 20 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0563 ordered_query1108
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 16 27 8
        98 2 25 19 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query2428 ordered_query1817
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 27 16 8
        70 2 27 10 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2439 ordered_query1080
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0766 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0536_1153 :
    rowColumnCheck integerGrams directData pair0536 1153 = true := by
  apply row_decoded_column integerGrams directData pair0536 pair1153
    1153 pair_query1153.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0536 pair1153
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0536 pair1153
      8 36 20 23 181455657647865285794310501300
      (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675)
      pair_query0536.permutations pair_query1153.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0536 pair1153
        536 1153 36 2 8 10 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0536 pair_query1153
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 20 23 36
        66 2 8 20 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0556 ordered_query1577
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 23 20 36
        102 2 1 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0559 ordered_query1376
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 20 23 8
        102 2 27 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2432 ordered_query1549
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0766 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 23 20 8
        66 2 25 19 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query2435 ordered_query1348
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
  · exact scalar030_00

theorem coefficient_0536_1205 :
    rowColumnCheck integerGrams directData pair0536 1205 = true := by
  apply row_decoded_column integerGrams directData pair0536 pair1205
    1205 pair_query1205.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0536 pair1205
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0536 pair1205
      8 36 21 29 0
      0 0 0 0
      pair_query0536.permutations pair_query1205.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0536 pair1205
        536 1205 36 2 8 13 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0536 pair_query1205
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 29 36
        2 1 5 26 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0557 ordered_query1979
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 29 21 36
        38 2 8 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0565 ordered_query1443
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 21 29 8
        38 2 27 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2433 ordered_query1951
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 29 21 8
        2 1 36 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2441 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1455 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0536_1249 :
    rowColumnCheck integerGrams directData pair0536 1249 = true := by
  apply row_decoded_column integerGrams directData pair0536 pair1249
    1249 pair_query1249.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0536 pair1249
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0536 pair1249
      8 36 22 28 0
      0 0 0 0
      pair_query0536.permutations pair_query1249.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0536 pair1249
        536 1249 36 2 8 12 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0536 pair_query1249
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 22 28 36
        6 2 8 22 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0558 ordered_query1912
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 22 36
        34 1 5 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query1510
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 22 28 8
        34 1 36 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2434 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1455 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 28 22 8
        6 2 27 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2440 ordered_query1482
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0536_1932 :
    rowColumnCheck integerGrams directData pair0536 1932 = true := by
  apply row_decoded_column integerGrams directData pair0536 pair1932
    1932 pair_query1932.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0536 pair1932
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0536 pair1932
      8 36 41 46 0
      0 0 0 0
      pair_query0536.permutations pair_query1932.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0536 pair1932
        536 1932 36 2 8 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0536 pair_query1932
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 41 46 36
        65 2 8 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0577 ordered_query3118
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 46 41 36
        101 3 0 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0582 ordered_query2783
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 41 46 8
        101 3 4 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2453 ordered_query3090
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 46 41 8
        65 2 7 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2458 ordered_query2755
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0536_2147 :
    rowColumnCheck integerGrams directData pair0536 2147 = true := by
  apply row_decoded_column integerGrams directData pair0536 pair2147
    2147 pair_query2147.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0536 pair2147
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0536 pair2147
      8 36 51 56 0
      0 0 0 0
      pair_query0536.permutations pair_query2147.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0536 pair2147
        536 2147 36 2 8 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0536 pair_query2147
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 51 56 36
        81 2 8 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0587 ordered_query3788
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 56 51 36
        117 3 0 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0592 ordered_query3453
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 51 56 8
        117 3 4 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2463 ordered_query3760
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 56 51 8
        81 2 7 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2468 ordered_query3425
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0536_2262 :
    rowColumnCheck integerGrams directData pair0536 2262 = true := by
  apply row_decoded_column integerGrams directData pair0536 pair2262
    2262 pair_query2262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0536 pair2262
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0536 pair2262
      8 36 61 66 0
      0 0 0 0
      pair_query0536.permutations pair_query2262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0536 pair2262
        536 2262 36 2 8 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0536 pair_query2262
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 61 66 36
        80 2 8 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0597 ordered_query4458
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 66 61 36
        116 3 0 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0602 ordered_query4123
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 61 66 8
        116 3 4 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2473 ordered_query4430
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 66 61 8
        80 2 7 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2478 ordered_query4095
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0537_0042 :
    rowColumnCheck integerGrams directData pair0537 42 = true := by
  apply row_decoded_column integerGrams directData pair0537 pair0042
    42 pair_query0042.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0537 pair0042
    23865452385123749400000000000 0 4
    (67398836537597635182308316120 + ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0537 pair0042
      8 37 0 42 67398836537597635182308316120
      (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110)
      pair_query0537.permutations pair_query0042.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0537 pair0042
        537 42 69 2 1 0 14
        1 1 67398836537597635182308316120 67398836537597635182308316120
        _ _ IntegerQuarticData.holo2 pair_query0537 pair_query0042
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 42 37
        68 1 10 17 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query0536 ordered_query2851
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 42 0 37
        1 1 5 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query0578 ordered_query0037
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 0 42 8
        1 1 10 15 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query2479 ordered_query2822
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 42 0 8
        68 1 7 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query2521 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0280 (by decide +kernel))
  · exact scalar030_05

theorem coefficient_0537_0301 :
    rowColumnCheck integerGrams directData pair0537 301 = true := by
  apply row_decoded_column integerGrams directData pair0537 pair0301
    301 pair_query0301.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0537 pair0301
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0537 pair0301
      8 37 4 43 0
      0 0 0 0
      pair_query0537.permutations pair_query0301.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0537 pair0301
        537 301 69 2 1 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0537 pair_query0301
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 43 37
        64 1 20 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0540 ordered_query2918
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0817 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 43 4 37
        5 2 8 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0579 ordered_query0305
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 4 43 8
        5 2 10 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2483 ordered_query2889
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 43 4 8
        64 1 7 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2522 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0310 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0537_0537 :
    rowColumnCheck integerGrams directData pair0537 537 = true := by
  apply row_decoded_column integerGrams directData pair0537 pair0537
    537 pair_query0537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0537 pair0537
    23865452385123749400000000000 16 4
    (59470379323669476077822786880 + (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0537 pair0537
      8 37 8 37 59470379323669476077822786880
      47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960
      pair_query0537.permutations pair_query0537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0537 pair0537
        537 537 69 2 1 1 14
        1 1 59470379323669476077822786880 59470379323669476077822786880
        _ _ IntegerQuarticData.holo2 pair_query0537 pair_query0537
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 37 37
        0 0 8 37 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query0544 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0573 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 37 8 37
        69 2 1 1 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query0573 ordered_query0573
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 8 37 8
        69 2 10 10 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query2487 ordered_query2487
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 8 8
        0 0 37 8 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query2516 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2487 (by decide +kernel))
  · exact scalar030_07

theorem coefficient_0537_0596 :
    rowColumnCheck integerGrams directData pair0537 596 = true := by
  apply row_decoded_column integerGrams directData pair0537 pair0596
    596 pair_query0596.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0537 pair0596
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0537 pair0596
      8 37 9 38 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0537.permutations pair_query0596.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0537 pair0596
        537 596 69 2 1 2 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0537 pair_query0596
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 38 37
        8 1 2 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query2583
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 38 9 37
        77 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0574 ordered_query0640
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 9 38 8
        77 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2488 ordered_query2554
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 38 9 8
        8 1 7 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2517 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0292 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0537_0654 :
    rowColumnCheck integerGrams directData pair0537 654 = true := by
  apply row_decoded_column integerGrams directData pair0537 pair0654
    654 pair_query0654.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0537 pair0654
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0537 pair0654
      8 37 10 39 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0537.permutations pair_query0654.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0537 pair0654
        537 654 69 2 1 3 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0537 pair_query0654
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 39 37
        136 1 2 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query2650
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 39 10 37
        205 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0575 ordered_query0707
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 10 39 8
        205 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2489 ordered_query2621
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 39 10 8
        136 1 7 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2518 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0292 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0537_0711 :
    rowColumnCheck integerGrams directData pair0537 711 = true := by
  apply row_decoded_column integerGrams directData pair0537 pair0711
    711 pair_query0711.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0537 pair0711
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0537 pair0711
      8 37 11 40 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0537.permutations pair_query0711.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0537 pair0711
        537 711 69 2 1 4 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0537 pair_query0711
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 40 37
        128 1 2 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query2717
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 40 11 37
        197 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0576 ordered_query0774
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 11 40 8
        197 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2490 ordered_query2688
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 40 11 8
        128 1 7 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2519 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0292 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0537_0767 :
    rowColumnCheck integerGrams directData pair0537 767 = true := by
  apply row_decoded_column integerGrams directData pair0537 pair0767
    767 pair_query0767.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0537 pair0767
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0537 pair0767
      8 37 12 41 0
      0 0 0 0
      pair_query0537.permutations pair_query0767.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0537 pair0767
        537 767 69 2 1 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0537 pair_query0767
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 41 37
        4 1 20 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0548 ordered_query2784
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0817 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 41 12 37
        65 2 8 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0577 ordered_query0841
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 12 41 8
        65 2 10 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2491 ordered_query2755
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 41 12 8
        4 1 7 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2520 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0310 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0537_1220 :
    rowColumnCheck integerGrams directData pair0537 1220 = true := by
  apply row_decoded_column integerGrams directData pair0537 pair1220
    1220 pair_query1220.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0537 pair1220
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0537 pair1220
      8 37 21 44 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0537.permutations pair_query1220.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0537 pair1220
        537 1220 69 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0537 pair_query1220
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 44 37
        2 1 5 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0557 ordered_query2985
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 44 21 37
        71 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0580 ordered_query1444
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 21 44 8
        71 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2500 ordered_query2956
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 44 21 8
        2 1 7 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2523 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0295 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0537_1515 :
    rowColumnCheck integerGrams directData pair0537 1515 = true := by
  apply row_decoded_column integerGrams directData pair0537 pair1515
    1515 pair_query1515.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0537 pair1515
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0537 pair1515
      8 37 28 45 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0537.permutations pair_query1515.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0537 pair1515
        537 1515 69 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0537 pair_query1515
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 45 37
        34 1 5 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query3052
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 45 28 37
        103 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0581 ordered_query1913
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 28 45 8
        103 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2507 ordered_query3023
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 45 28 8
        34 1 7 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2524 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0295 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0537_1761 :
    rowColumnCheck integerGrams directData pair0537 1761 = true := by
  apply row_decoded_column integerGrams directData pair0537 pair1761
    1761 pair_query1761.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0537 pair1761
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0537 pair1761
      8 37 35 46 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0537.permutations pair_query1761.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0537 pair1761
        537 1761 69 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0537 pair_query1761
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 46 37
        32 1 5 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query3119
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 46 35 37
        101 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0582 ordered_query2382
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 35 46 8
        101 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2514 ordered_query3090
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 46 35 8
        32 1 7 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2525 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0295 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0537_2083 :
    rowColumnCheck integerGrams directData pair0537 2083 = true := by
  apply row_decoded_column integerGrams directData pair0537 pair2083
    2083 pair_query2083.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0537 pair2083
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0537 pair2083
      8 37 47 62 0
      0 0 0 0
      pair_query0537.permutations pair_query2083.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0537 pair2083
        537 2083 69 2 1 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0537 pair_query2083
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 47 62 37
        85 2 1 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0583 ordered_query4191
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 62 47 37
        16 1 5 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0598 ordered_query3186
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0220 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 47 62 8
        16 1 30 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2526 ordered_query4162
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 62 47 8
        85 2 20 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2541 ordered_query3157
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0570 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0537_2154 :
    rowColumnCheck integerGrams directData pair0537 2154 = true := by
  apply row_decoded_column integerGrams directData pair0537 pair2154
    2154 pair_query2154.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0537 pair2154
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0537 pair2154
      8 37 51 63 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query0537.permutations pair_query2154.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0537 pair2154
        537 2154 69 2 1 12 14
        1 (-1) 48757056057902854962638029692 (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query0537 pair_query2154
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 51 63 37
        81 2 8 25 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0587 ordered_query4258
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 63 51 37
        20 2 8 21 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0599 ordered_query3454
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 51 63 8
        20 2 24 19 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query2530 ordered_query4229
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 63 51 8
        81 2 20 19 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query2542 ordered_query3425
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
  · exact scalar056_00

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
