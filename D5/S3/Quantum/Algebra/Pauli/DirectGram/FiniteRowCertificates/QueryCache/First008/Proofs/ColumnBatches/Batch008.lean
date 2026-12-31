/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch008
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch008.coefficient_0515_1103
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.MapsAndSupport028
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Pairs028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0515_1103 :
    rowColumnCheck integerGrams directData pair0515 1103 = true := by
  apply row_decoded_column integerGrams directData pair0515 pair1103
    1103 pair_query1103.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair1103
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0515 pair1103
      8 15 19 20 0
      0 0 0 0
      pair_query0515.permutations pair_query1103.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0515 pair1103
        515 1103 132 2 10 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0515 pair_query1103
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 19 20 15
        198 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0555 ordered_query1355
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 20 19 15
        66 2 8 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0556 ordered_query1288
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 19 20 8
        66 2 4 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1024 ordered_query1348
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 20 19 8
        198 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1025 ordered_query1281
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0515_1418 :
    rowColumnCheck integerGrams directData pair0515 1418 = true := by
  apply row_decoded_column integerGrams directData pair0515 pair1418
    1418 pair_query1418.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair1418
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0515 pair1418
      8 15 26 27 0
      0 0 0 0
      pair_query0515.permutations pair_query1418.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0515 pair1418
        515 1418 132 2 10 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0515 pair_query1418
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 26 27 15
        230 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0562 ordered_query1824
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 27 26 15
        98 2 8 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0563 ordered_query1757
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 26 27 8
        98 2 4 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1031 ordered_query1817
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 27 26 8
        230 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1032 ordered_query1750
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0515_1684 :
    rowColumnCheck integerGrams directData pair0515 1684 = true := by
  apply row_decoded_column integerGrams directData pair0515 pair1684
    1684 pair_query1684.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair1684
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0515 pair1684
      8 15 33 34 0
      0 0 0 0
      pair_query0515.permutations pair_query1684.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0515 pair1684
        515 1684 132 2 10 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0515 pair_query1684
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 33 34 15
        228 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0569 ordered_query2293
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 34 33 15
        96 2 8 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0570 ordered_query2226
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 33 34 8
        96 2 4 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1038 ordered_query2286
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 34 33 8
        228 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1039 ordered_query2219
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0515_1901 :
    rowColumnCheck integerGrams directData pair0515 1901 = true := by
  apply row_decoded_column integerGrams directData pair0515 pair1901
    1901 pair_query1901.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair1901
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0515 pair1901
      8 15 40 41 0
      0 0 0 0
      pair_query0515.permutations pair_query1901.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0515 pair1901
        515 1901 132 2 10 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0515 pair_query1901
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 40 41 15
        197 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0576 ordered_query2762
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 41 40 15
        65 2 8 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0577 ordered_query2695
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 40 41 8
        65 2 4 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1045 ordered_query2755
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 41 40 8
        197 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1046 ordered_query2688
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0515_2126 :
    rowColumnCheck integerGrams directData pair0515 2126 = true := by
  apply row_decoded_column integerGrams directData pair0515 pair2126
    2126 pair_query2126.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair2126
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0515 pair2126
      8 15 50 51 0
      0 0 0 0
      pair_query0515.permutations pair_query2126.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0515 pair2126
        515 2126 132 2 10 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0515 pair_query2126
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 50 51 15
        213 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0586 ordered_query3432
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 51 50 15
        81 2 8 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0587 ordered_query3365
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 50 51 8
        81 2 4 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1055 ordered_query3425
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 51 50 8
        213 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1056 ordered_query3358
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0515_2251 :
    rowColumnCheck integerGrams directData pair0515 2251 = true := by
  apply row_decoded_column integerGrams directData pair0515 pair2251
    2251 pair_query2251.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair2251
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0515 pair2251
      8 15 60 61 0
      0 0 0 0
      pair_query0515.permutations pair_query2251.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0515 pair2251
        515 2251 132 2 10 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0515 pair_query2251
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 60 61 15
        212 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0596 ordered_query4102
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 61 60 15
        80 2 8 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0597 ordered_query4035
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 60 61 8
        80 2 4 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1065 ordered_query4095
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 61 60 8
        212 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1066 ordered_query4028
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0516_0021 :
    rowColumnCheck integerGrams directData pair0516 21 = true := by
  apply row_decoded_column integerGrams directData pair0516 pair0021
    21 pair_query0021.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair0021
    23865452385123749400000000000 0 4
    (67398836537597635182308316120 + ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0516 pair0021
      8 16 0 21 67398836537597635182308316120
      (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110)
      pair_query0516.permutations pair_query0021.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0516 pair0021
        516 21 70 2 1 0 14
        1 1 67398836537597635182308316120 67398836537597635182308316120
        _ _ IntegerQuarticData.holo2 pair_query0516 pair_query0021
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 21 16
        68 1 10 14 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query0536 ordered_query1423
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 0 16
        2 1 5 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query0557 ordered_query0016
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 0 21 8
        2 1 10 15 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query1072 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 21 0 8
        68 1 4 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query1093 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0160 (by decide +kernel))
  · exact scalar030_05

theorem coefficient_0516_0280 :
    rowColumnCheck integerGrams directData pair0516 280 = true := by
  apply row_decoded_column integerGrams directData pair0516 pair0280
    280 pair_query0280.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair0280
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0516 pair0280
      8 16 4 22 0
      0 0 0 0
      pair_query0516.permutations pair_query0280.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0516 pair0280
        516 280 70 2 1 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0516 pair_query0280
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 22 16
        64 1 20 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0540 ordered_query1490
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0814 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 22 4 16
        6 2 8 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0558 ordered_query0284
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 4 22 8
        6 2 10 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1076 ordered_query1482
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 22 4 8
        64 1 4 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1094 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0190 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0516_0516 :
    rowColumnCheck integerGrams directData pair0516 516 = true := by
  apply row_decoded_column integerGrams directData pair0516 pair0516
    516 pair_query0516.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair0516
    23865452385123749400000000000 16 4
    (59470379323669476077822786880 + (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0516 pair0516
      8 16 8 16 59470379323669476077822786880
      47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960
      pair_query0516.permutations pair_query0516.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0516 pair0516
        516 516 70 2 1 1 14
        1 1 59470379323669476077822786880 59470379323669476077822786880
        _ _ IntegerQuarticData.holo2 pair_query0516 pair_query0516
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 16 16
        0 0 8 16 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query0544 ordered_query1088
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 16 8 16
        70 2 1 1 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query0552 ordered_query0552
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 8 16 8
        70 2 10 10 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query1080 ordered_query1080
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 16 8 8
        0 0 16 8 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query1088 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1080 (by decide +kernel))
  · exact scalar030_07

theorem coefficient_0516_0575 :
    rowColumnCheck integerGrams directData pair0516 575 = true := by
  apply row_decoded_column integerGrams directData pair0516 pair0575
    575 pair_query0575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair0575
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0516 pair0575
      8 16 9 17 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0516.permutations pair_query0575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0516 pair0575
        516 575 70 2 1 2 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0516 pair_query0575
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 17 16
        8 1 2 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query1155
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 17 9 16
        78 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0553 ordered_query0619
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 9 17 8
        78 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1081 ordered_query1147
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 17 9 8
        8 1 4 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1089 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0172 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0516_0633 :
    rowColumnCheck integerGrams directData pair0516 633 = true := by
  apply row_decoded_column integerGrams directData pair0516 pair0633
    633 pair_query0633.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair0633
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0516 pair0633
      8 16 10 18 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0516.permutations pair_query0633.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0516 pair0633
        516 633 70 2 1 3 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0516 pair_query0633
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 18 16
        136 1 2 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query1222
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 18 10 16
        206 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0554 ordered_query0686
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 10 18 8
        206 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1082 ordered_query1214
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 18 10 8
        136 1 4 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1090 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0172 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0516_0690 :
    rowColumnCheck integerGrams directData pair0516 690 = true := by
  apply row_decoded_column integerGrams directData pair0516 pair0690
    690 pair_query0690.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair0690
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0516 pair0690
      8 16 11 19 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0516.permutations pair_query0690.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0516 pair0690
        516 690 70 2 1 4 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0516 pair_query0690
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 19 16
        128 1 2 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query1289
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 19 11 16
        198 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0555 ordered_query0753
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 11 19 8
        198 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1083 ordered_query1281
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 19 11 8
        128 1 4 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1091 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0172 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0516_0746 :
    rowColumnCheck integerGrams directData pair0516 746 = true := by
  apply row_decoded_column integerGrams directData pair0516 pair0746
    746 pair_query0746.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair0746
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0516 pair0746
      8 16 12 20 0
      0 0 0 0
      pair_query0516.permutations pair_query0746.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0516 pair0746
        516 746 70 2 1 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0516 pair_query0746
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 20 16
        4 1 20 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0548 ordered_query1356
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0814 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 20 12 16
        66 2 8 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0556 ordered_query0820
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 12 20 8
        66 2 10 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1084 ordered_query1348
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 20 12 8
        4 1 4 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1092 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0190 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0516_1300 :
    rowColumnCheck integerGrams directData pair0516 1300 = true := by
  apply row_decoded_column integerGrams directData pair0516 pair1300
    1300 pair_query1300.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair1300
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0516 pair1300
      8 16 23 35 0
      0 0 0 0
      pair_query0516.permutations pair_query1300.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0516 pair1300
        516 1300 70 2 1 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0516 pair_query1300
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 23 35 16
        102 2 1 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0559 ordered_query2361
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 23 16
        32 1 5 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query1557
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0220 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 23 35 8
        32 1 30 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1095 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 35 23 8
        102 2 20 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1107 ordered_query1549
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0570 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0516_1467 :
    rowColumnCheck integerGrams directData pair0516 1467 = true := by
  apply row_decoded_column integerGrams directData pair0516 pair1467
    1467 pair_query1467.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair1467
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0516 pair1467
      8 16 27 36 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query0516.permutations pair_query1467.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0516 pair1467
        516 1467 70 2 1 12 14
        1 (-1) 48757056057902854962638029692 (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query0516 pair_query1467
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 27 36 16
        98 2 8 25 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0563 ordered_query2428
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 36 27 16
        36 2 8 21 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0572 ordered_query1825
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 27 36 8
        36 2 24 19 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1099 ordered_query2420
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 36 27 8
        98 2 20 19 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1108 ordered_query1817
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_0516_1500 :
    rowColumnCheck integerGrams directData pair0516 1500 = true := by
  apply row_decoded_column integerGrams directData pair0516 pair1500
    1500 pair_query1500.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair1500
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0516 pair1500
      8 16 28 30 0
      0 0 0 0
      pair_query0516.permutations pair_query1500.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0516 pair1500
        516 1500 70 2 1 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0516 pair_query1500
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 30 16
        34 1 5 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query2026
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 30 28 16
        100 2 1 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0566 ordered_query1892
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 28 30 8
        100 2 24 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1100 ordered_query2018
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0682 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 30 28 8
        34 1 20 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1102 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0815 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0516_1542 :
    rowColumnCheck integerGrams directData pair0516 1542 = true := by
  apply row_decoded_column integerGrams directData pair0516 pair1542
    1542 pair_query1542.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair1542
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0516 pair1542
      8 16 29 34 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query0516.permutations pair_query1542.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0516 pair1542
        516 1542 70 2 1 13 14
        1 (-1) (-48757056057902854962638029692) 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query0516 pair_query1542
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 29 34 16
        38 2 8 25 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0565 ordered_query2294
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 34 29 16
        96 2 8 21 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0570 ordered_query1959
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 29 34 8
        96 2 24 19 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1101 ordered_query2286
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 34 29 8
        38 2 20 19 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1106 ordered_query1951
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_0516_1955 :
    rowColumnCheck integerGrams directData pair0516 1955 = true := by
  apply row_decoded_column integerGrams directData pair0516 pair1955
    1955 pair_query1955.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair1955
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0516 pair1955
      8 16 42 44 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0516.permutations pair_query1955.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0516 pair1955
        516 1955 70 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0516 pair_query1955
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 42 44 16
        1 1 5 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0578 ordered_query2964
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 44 42 16
        71 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0580 ordered_query2830
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 42 44 8
        71 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1114 ordered_query2956
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 44 42 8
        1 1 7 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1116 ordered_query2822
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0295 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0516_2160 :
    rowColumnCheck integerGrams directData pair0516 2160 = true := by
  apply row_decoded_column integerGrams directData pair0516 pair2160
    2160 pair_query2160.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair2160
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0516 pair2160
      8 16 52 54 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0516.permutations pair_query2160.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0516 pair2160
        516 2160 70 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0516 pair_query2160
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 52 54 16
        17 1 5 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0588 ordered_query3634
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 54 52 16
        87 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0590 ordered_query3500
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 52 54 8
        87 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1124 ordered_query3626
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 54 52 8
        17 1 7 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1126 ordered_query3492
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0295 (by decide +kernel))
  · exact scalar063_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
