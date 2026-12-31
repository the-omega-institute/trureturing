/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch015
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch015.coefficient_0279_0279
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0279_0279 :
    rowColumnCheck integerGrams directData pair0279 279 = true := by
  apply row_decoded_column integerGrams directData pair0279 pair0279
    279 pair_query0279.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0279 pair0279
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0279 pair0279
      4 21 4 21 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0279.permutations pair_query0279.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0279 pair0279
        279 279 66 2 9 9 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0279 pair_query0279
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 21 21
        0 0 4 21 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 21 4 21
        66 2 9 9 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0289 ordered_query0289
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 4 21 4
        66 2 18 18 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query1411 ordered_query1411
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0522 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 4 4
        0 0 21 4 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1428 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1411 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0279_0520 :
    rowColumnCheck integerGrams directData pair0279 520 = true := by
  apply row_decoded_column integerGrams directData pair0279 pair0520
    520 pair_query0520.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0279 pair0520
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0279 pair0520
      4 21 8 20 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0279.permutations pair_query0520.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0279 pair0520
        279 520 66 2 9 8 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0279 pair_query0520
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 20 21
        64 1 30 34 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0276 ordered_query1361
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 8 21
        2 1 4 5 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 20 4
        2 1 15 14 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query1415 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 20 8 4
        64 1 24 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1427 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0980 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0279_0742 :
    rowColumnCheck integerGrams directData pair0279 742 = true := by
  apply row_decoded_column integerGrams directData pair0279 pair0742
    742 pair_query0742.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0279 pair0742
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0279 pair0742
      4 21 12 16 0
      0 0 0 0
      pair_query0279.permutations pair_query0742.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0279 pair0742
        279 742 66 2 9 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0279 pair_query0742
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 16 21
        68 1 20 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0280 ordered_query1093
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0804 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 16 12 21
        6 2 1 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0284 ordered_query0825
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 12 16 4
        6 2 18 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1419 ordered_query1076
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 16 12 4
        68 1 14 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1423 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0590 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0279_0797 :
    rowColumnCheck integerGrams directData pair0279 797 = true := by
  apply row_decoded_column integerGrams directData pair0279 pair0797
    797 pair_query0797.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0279 pair0797
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0279 pair0797
      4 21 13 17 0
      0 0 0 0
      pair_query0279.permutations pair_query0797.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0279 pair0797
        279 797 66 2 9 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0279 pair_query0797
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 13 17 21
        76 2 20 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0281 ordered_query1160
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 17 13 21
        14 3 1 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0285 ordered_query0892
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 13 17 4
        14 3 12 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1420 ordered_query1143
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 17 13 4
        76 2 11 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1424 ordered_query0875
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0279_0851 :
    rowColumnCheck integerGrams directData pair0279 851 = true := by
  apply row_decoded_column integerGrams directData pair0279 pair0851
    851 pair_query0851.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0279 pair0851
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0279 pair0851
      4 21 14 18 0
      0 0 0 0
      pair_query0279.permutations pair_query0851.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0279 pair0851
        279 851 66 2 9 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0279 pair_query0851
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 14 18 21
        204 2 20 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0282 ordered_query1227
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 18 14 21
        142 3 1 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0286 ordered_query0959
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 14 18 4
        142 3 12 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1421 ordered_query1210
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 18 14 4
        204 2 11 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1425 ordered_query0942
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0279_0904 :
    rowColumnCheck integerGrams directData pair0279 904 = true := by
  apply row_decoded_column integerGrams directData pair0279 pair0904
    904 pair_query0904.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0279 pair0904
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0279 pair0904
      4 21 15 19 0
      0 0 0 0
      pair_query0279.permutations pair_query0904.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0279 pair0904
        279 904 66 2 9 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0279 pair_query0904
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 15 19 21
        196 2 20 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0283 ordered_query1294
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 19 15 21
        134 3 1 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0287 ordered_query1026
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 15 19 4
        134 3 12 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1422 ordered_query1277
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 19 15 4
        196 2 11 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1426 ordered_query1009
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0279_1301 :
    rowColumnCheck integerGrams directData pair0279 1301 = true := by
  apply row_decoded_column integerGrams directData pair0279 pair1301
    1301 pair_query1301.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0279 pair1301
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0279 pair1301
      4 21 23 36 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0279.permutations pair_query1301.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0279 pair1301
        279 1301 66 2 9 10 14
        (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0279 pair_query1301
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 23 36 21
        38 2 1 27 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0291 ordered_query2433
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 36 23 21
        100 2 8 20 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0304 ordered_query1562
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 23 36 4
        100 2 25 19 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query1430 ordered_query2416
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 36 23 4
        38 2 22 10 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1443 ordered_query1545
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0626 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0279_1466 :
    rowColumnCheck integerGrams directData pair0279 1466 = true := by
  apply row_decoded_column integerGrams directData pair0279 pair1466
    1466 pair_query1466.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0279 pair1466
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0279 pair1466
      4 21 27 35 0
      0 0 0 0
      pair_query0279.permutations pair_query1466.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0279 pair1466
        279 1466 66 2 9 13 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0279 pair_query1466
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 35 21
        34 1 4 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query2366
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 35 27 21
        96 2 9 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0303 ordered_query1830
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 27 35 4
        96 2 26 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1434 ordered_query2349
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0746 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 35 27 4
        34 1 25 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1442 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1014 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0279_1504 :
    rowColumnCheck integerGrams directData pair0279 1504 = true := by
  apply row_decoded_column integerGrams directData pair0279 pair1504
    1504 pair_query1504.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0279 pair1504
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0279 pair1504
      4 21 28 34 0
      0 0 0 0
      pair_query0279.permutations pair_query1504.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0279 pair1504
        279 1504 66 2 9 12 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0279 pair_query1504
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 28 34 21
        98 2 9 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0296 ordered_query2299
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 28 21
        32 1 4 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 34 4
        32 1 35 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1435 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 34 28 4
        98 2 22 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1441 ordered_query1880
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0634 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0279_1538 :
    rowColumnCheck integerGrams directData pair0279 1538 = true := by
  apply row_decoded_column integerGrams directData pair0279 pair1538
    1538 pair_query1538.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0279 pair1538
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0279 pair1538
      4 21 29 30 181455657647865285794310501300
      (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675)
      pair_query0279.permutations pair_query1538.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0279 pair1538
        279 1538 66 2 9 11 14
        (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0279 pair_query1538
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 29 30 21
        102 2 8 24 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0297 ordered_query2031
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 30 29 21
        36 2 1 23 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0298 ordered_query1964
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 29 30 4
        36 2 26 10 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1436 ordered_query2014
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 30 29 4
        102 2 21 19 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query1437 ordered_query1947
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
  · exact scalar030_00

theorem coefficient_0279_1979 :
    rowColumnCheck integerGrams directData pair0279 1979 = true := by
  apply row_decoded_column integerGrams directData pair0279 pair1979
    1979 pair_query1979.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0279 pair1979
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0279 pair1979
      4 21 43 44 0
      0 0 0 0
      pair_query0279.permutations pair_query1979.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0279 pair1979
        279 1979 66 2 9 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0279 pair_query1979
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 43 44 21
        69 2 8 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0311 ordered_query2969
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 44 43 21
        7 3 0 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0312 ordered_query2902
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 43 44 4
        7 3 3 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1450 ordered_query2952
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 44 43 4
        69 2 5 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1451 ordered_query2885
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0279_2174 :
    rowColumnCheck integerGrams directData pair0279 2174 = true := by
  apply row_decoded_column integerGrams directData pair0279 pair2174
    2174 pair_query2174.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0279 pair2174
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0279 pair2174
      4 21 53 54 0
      0 0 0 0
      pair_query0279.permutations pair_query2174.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0279 pair2174
        279 2174 66 2 9 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0279 pair_query2174
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 53 54 21
        85 2 8 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0321 ordered_query3639
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 54 53 21
        23 3 0 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0322 ordered_query3572
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 53 54 4
        23 3 3 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1460 ordered_query3622
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 54 53 4
        85 2 5 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1461 ordered_query3555
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0279_2269 :
    rowColumnCheck integerGrams directData pair0279 2269 = true := by
  apply row_decoded_column integerGrams directData pair0279 pair2269
    2269 pair_query2269.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0279 pair2269
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0279 pair2269
      4 21 63 64 0
      0 0 0 0
      pair_query0279.permutations pair_query2269.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0279 pair2269
        279 2269 66 2 9 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0279 pair_query2269
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 63 64 21
        84 2 8 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0331 ordered_query4309
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 64 63 21
        22 3 0 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0332 ordered_query4242
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 63 64 4
        22 3 3 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1470 ordered_query4292
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 64 63 4
        84 2 5 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1471 ordered_query4225
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0280_0021 :
    rowColumnCheck integerGrams directData pair0280 21 = true := by
  apply row_decoded_column integerGrams directData pair0280 pair0021
    21 pair_query0021.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0280 pair0021
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0280 pair0021
      4 22 0 21 0
      0 0 0 0
      pair_query0280.permutations pair_query0021.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0280 pair0021
        280 21 70 2 8 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0280 pair_query0021
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 0 21 22
        4 1 10 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0268 ordered_query1429
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0424 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 21 0 22
        66 2 9 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0289 ordered_query0022
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 0 21 4
        66 2 17 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1474 ordered_query1411
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 21 0 4
        4 1 34 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1495 ordered_query0004
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1360 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0280_0280 :
    rowColumnCheck integerGrams directData pair0280 280 = true := by
  apply row_decoded_column integerGrams directData pair0280 pair0280
    280 pair_query0280.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0280 pair0280
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0280 pair0280
      4 22 4 22 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0280.permutations pair_query0280.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0280 pair0280
        280 280 70 2 8 8 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0280 pair_query0280
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 22 22
        0 0 4 22 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query1496
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 22 4 22
        70 2 8 8 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0290 ordered_query0290
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 4 22 4
        70 2 19 19 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query1478 ordered_query1478
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 22 4 4
        0 0 22 4 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1496 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1478 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0280_0516 :
    rowColumnCheck integerGrams directData pair0280 516 = true := by
  apply row_decoded_column integerGrams directData pair0280 pair0516
    516 pair_query0516.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0280 pair0516
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0280 pair0516
      4 22 8 16 0
      0 0 0 0
      pair_query0280.permutations pair_query0516.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0280 pair0516
        280 516 70 2 8 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0280 pair_query0516
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 16 22
        64 1 30 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0276 ordered_query1094
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 16 8 22
        6 2 1 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0284 ordered_query0558
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 8 16 4
        6 2 19 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1482 ordered_query1076
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 16 8 4
        64 1 14 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1490 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0580 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0280_0575 :
    rowColumnCheck integerGrams directData pair0280 575 = true := by
  apply row_decoded_column integerGrams directData pair0280 pair0575
    575 pair_query0575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0280 pair0575
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0280 pair0575
      4 22 9 17 0
      0 0 0 0
      pair_query0280.permutations pair_query0575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0280 pair0575
        280 575 70 2 8 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0280 pair_query0575
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 9 17 22
        72 2 24 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0277 ordered_query1161
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0674 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 17 9 22
        14 3 1 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0285 ordered_query0625
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 9 17 4
        14 3 13 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1483 ordered_query1143
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 17 9 4
        72 2 11 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1491 ordered_query0607
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0329 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0280_0633 :
    rowColumnCheck integerGrams directData pair0280 633 = true := by
  apply row_decoded_column integerGrams directData pair0280 pair0633
    633 pair_query0633.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0280 pair0633
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0280 pair0633
      4 22 10 18 0
      0 0 0 0
      pair_query0280.permutations pair_query0633.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0280 pair0633
        280 633 70 2 8 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0280 pair_query0633
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 10 18 22
        200 2 24 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0278 ordered_query1228
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0674 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 18 10 22
        142 3 1 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0286 ordered_query0692
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 10 18 4
        142 3 13 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1484 ordered_query1210
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 18 10 4
        200 2 11 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1492 ordered_query0674
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0329 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0280_0690 :
    rowColumnCheck integerGrams directData pair0280 690 = true := by
  apply row_decoded_column integerGrams directData pair0280 pair0690
    690 pair_query0690.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0280 pair0690
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0280 pair0690
      4 22 11 19 0
      0 0 0 0
      pair_query0280.permutations pair_query0690.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0280 pair0690
        280 690 70 2 8 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0280 pair_query0690
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 11 19 22
        192 2 24 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0279 ordered_query1295
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0674 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 19 11 22
        134 3 1 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0287 ordered_query0759
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 11 19 4
        134 3 13 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1485 ordered_query1277
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 19 11 4
        192 2 11 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1493 ordered_query0741
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0329 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0280_0746 :
    rowColumnCheck integerGrams directData pair0280 746 = true := by
  apply row_decoded_column integerGrams directData pair0280 pair0746
    746 pair_query0746.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0280 pair0746
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0280 pair0746
      4 22 12 20 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0280.permutations pair_query0746.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0280 pair0746
        280 746 70 2 8 9 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0280 pair_query0746
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 20 22
        68 1 20 24 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0280 ordered_query1362
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0824 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 12 22
        2 1 4 6 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query0826
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 12 20 4
        2 1 16 14 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query1486 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0654 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 20 12 4
        68 1 34 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1494 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1390 (by decide +kernel))
  · exact scalar030_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
