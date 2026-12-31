/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First037/ColumnBatches/Batch023
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First037/ColumnBatches/Batch023.coefficient_1838_1230
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1838_1230 :
    rowColumnCheck integerGrams directData pair1838 1230 = true := by
  apply row_decoded_column integerGrams directData pair1838 pair1230
    1230 pair_query1230.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1838 pair1230
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1838 pair1230
      37 62 21 54 0
      0 0 0 0
      pair_query1838.permutations pair_query1230.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1838 pair1230
        1838 1230 85 2 10 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1838 pair_query1230
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 21 54 62
        71 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2500 ordered_query3680
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 54 21 62
        18 2 24 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2533 ordered_query1469
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 21 54 37
        18 2 15 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4175 ordered_query3655
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 54 21 37
        71 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4208 ordered_query1444
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1838_1525 :
    rowColumnCheck integerGrams directData pair1838 1525 = true := by
  apply row_decoded_column integerGrams directData pair1838 pair1525
    1525 pair_query1525.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1838 pair1525
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1838 pair1525
      37 62 28 55 0
      0 0 0 0
      pair_query1838.permutations pair_query1525.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1838 pair1525
        1838 1525 85 2 10 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1838 pair_query1525
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 28 55 62
        103 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2507 ordered_query3747
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 55 28 62
        50 2 24 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2534 ordered_query1938
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 28 55 37
        50 2 15 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4182 ordered_query3722
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 55 28 37
        103 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4209 ordered_query1913
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1838_1771 :
    rowColumnCheck integerGrams directData pair1838 1771 = true := by
  apply row_decoded_column integerGrams directData pair1838 pair1771
    1771 pair_query1771.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1838 pair1771
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1838 pair1771
      37 62 35 56 0
      0 0 0 0
      pair_query1838.permutations pair_query1771.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1838 pair1771
        1838 1771 85 2 10 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1838 pair_query1771
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 35 56 62
        101 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2514 ordered_query3814
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 56 35 62
        48 2 24 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2535 ordered_query2407
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 35 56 37
        48 2 15 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4189 ordered_query3789
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 56 35 37
        101 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4210 ordered_query2382
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1838_1838 :
    rowColumnCheck integerGrams directData pair1838 1838 = true := by
  apply row_decoded_column integerGrams directData pair1838 pair1838
    1838 pair_query1838.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1838 pair1838
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1838 pair1838
      37 62 37 62 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query1838.permutations pair_query1838.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1838 pair1838
        1838 1838 85 2 10 10 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1838 pair_query1838
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 62 62
        0 0 37 62 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2516 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 62 37 62
        85 2 20 20 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query2541 ordered_query2541
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 37 62 37
        85 2 25 25 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query4191 ordered_query4191
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 37 37
        0 0 62 37 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query4216 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4191 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_1838_1949 :
    rowColumnCheck integerGrams directData pair1838 1949 = true := by
  apply row_decoded_column integerGrams directData pair1838 pair1949
    1949 pair_query1949.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1838 pair1949
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1838 pair1949
      37 62 41 63 0
      0 0 0 0
      pair_query1838.permutations pair_query1949.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1838 pair1949
        1838 1949 85 2 10 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1838 pair_query1949
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 41 63 62
        4 1 7 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2520 ordered_query4283
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 63 41 62
        81 2 20 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2542 ordered_query2809
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 41 63 37
        81 2 26 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4195 ordered_query4258
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 63 41 37
        4 1 29 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4217 ordered_query2784
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1177 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1838_1968 :
    rowColumnCheck integerGrams directData pair1838 1968 = true := by
  apply row_decoded_column integerGrams directData pair1838 pair1968
    1968 pair_query1968.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1838 pair1968
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1838 pair1968
      37 62 42 57 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query1838.permutations pair_query1968.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1838 pair1968
        1838 1968 85 2 10 11 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1838 pair_query1968
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 42 57 62
        68 1 7 9 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query2521 ordered_query3881
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 57 42 62
        17 1 20 25 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2536 ordered_query2876
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0825 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 42 57 37
        17 1 35 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query4196 ordered_query3856
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 57 42 37
        68 1 19 17 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query4211 ordered_query2851
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0777 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_1838_1996 :
    rowColumnCheck integerGrams directData pair1838 1996 = true := by
  apply row_decoded_column integerGrams directData pair1838 pair1996
    1996 pair_query1996.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1838 pair1996
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1838 pair1996
      37 62 43 61 0
      0 0 0 0
      pair_query1838.permutations pair_query1996.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1838 pair1996
        1838 1996 85 2 10 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1838 pair_query1996
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 43 61 62
        64 1 7 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2522 ordered_query4149
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 61 43 62
        21 2 20 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2540 ordered_query2943
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 43 61 37
        21 2 26 25 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4197 ordered_query4124
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 61 43 37
        64 1 29 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4215 ordered_query2918
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1177 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1839_0053 :
    rowColumnCheck integerGrams directData pair1839 53 = true := by
  apply row_decoded_column integerGrams directData pair1839 pair0053
    53 pair_query0053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1839 pair0053
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1839 pair0053
      37 63 0 53 0
      0 0 0 0
      pair_query1839.permutations pair_query0053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1839 pair0053
        1839 53 81 2 10 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1839 pair_query0053
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 0 53 63
        1 1 10 26 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2479 ordered_query3614
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0426 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 53 0 63
        80 2 24 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2532 ordered_query0063
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 0 53 37
        80 2 17 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4221 ordered_query3588
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 53 0 37
        1 1 36 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4274 ordered_query0037
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1440 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1839_0310 :
    rowColumnCheck integerGrams directData pair1839 310 = true := by
  apply row_decoded_column integerGrams directData pair1839 pair0310
    310 pair_query0310.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1839 pair0310
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1839 pair0310
      37 63 4 52 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query1839.permutations pair_query0310.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1839 pair0310
        1839 310 81 2 10 9 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1839 pair_query0310
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 4 52 63
        5 2 10 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2483 ordered_query3547
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 52 4 63
        84 2 24 8 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query2531 ordered_query0331
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 4 52 37
        84 2 19 21 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query4225 ordered_query3521
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 52 4 37
        5 2 27 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query4273 ordered_query0305
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_1839_0551 :
    rowColumnCheck integerGrams directData pair1839 551 = true := by
  apply row_decoded_column integerGrams directData pair1839 pair0551
    551 pair_query0551.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1839 pair0551
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1839 pair0551
      37 63 8 51 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query1839.permutations pair_query0551.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1839 pair0551
        1839 551 81 2 10 8 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1839 pair_query0551
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 8 51 63
        69 2 10 22 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2487 ordered_query3480
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 51 8 63
        20 2 24 8 28
        (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query2530 ordered_query0599
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 8 51 37
        20 2 19 21 28
        1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query4229 ordered_query3454
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 51 8 37
        69 2 27 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query4272 ordered_query0573
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_1839_0773 :
    rowColumnCheck integerGrams directData pair1839 773 = true := by
  apply row_decoded_column integerGrams directData pair1839 pair0773
    773 pair_query0773.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1839 pair0773
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1839 pair0773
      37 63 12 47 0
      0 0 0 0
      pair_query1839.permutations pair_query0773.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1839 pair0773
        1839 773 81 2 10 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1839 pair_query0773
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 12 47 63
        65 2 10 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2491 ordered_query3212
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 47 12 63
        16 1 30 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2526 ordered_query0867
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 12 47 37
        16 1 16 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4233 ordered_query3186
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0660 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 47 12 37
        65 2 25 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4268 ordered_query0841
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1839_0828 :
    rowColumnCheck integerGrams directData pair1839 828 = true := by
  apply row_decoded_column integerGrams directData pair1839 pair0828
    828 pair_query0828.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1839 pair0828
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1839 pair0828
      37 63 13 48 0
      0 0 0 0
      pair_query1839.permutations pair_query0828.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1839 pair0828
        1839 828 81 2 10 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1839 pair_query0828
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 13 48 63
        73 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2492 ordered_query3279
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 48 13 63
        24 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2527 ordered_query0934
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 13 48 37
        24 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4234 ordered_query3253
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 48 13 37
        73 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4269 ordered_query0908
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1839_0882 :
    rowColumnCheck integerGrams directData pair1839 882 = true := by
  apply row_decoded_column integerGrams directData pair1839 pair0882
    882 pair_query0882.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1839 pair0882
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1839 pair0882
      37 63 14 49 0
      0 0 0 0
      pair_query1839.permutations pair_query0882.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1839 pair0882
        1839 882 81 2 10 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1839 pair_query0882
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 14 49 63
        201 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2493 ordered_query3346
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 49 14 63
        152 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2528 ordered_query1001
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 14 49 37
        152 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4235 ordered_query3320
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 49 14 37
        201 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4270 ordered_query0975
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1839_0935 :
    rowColumnCheck integerGrams directData pair1839 935 = true := by
  apply row_decoded_column integerGrams directData pair1839 pair0935
    935 pair_query0935.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1839 pair0935
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1839 pair0935
      37 63 15 50 0
      0 0 0 0
      pair_query1839.permutations pair_query0935.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1839 pair0935
        1839 935 81 2 10 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1839 pair_query0935
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 15 50 63
        193 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2494 ordered_query3413
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 50 15 63
        144 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2529 ordered_query1068
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 15 50 37
        144 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4236 ordered_query3387
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 50 15 37
        193 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4271 ordered_query1042
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1839_1275 :
    rowColumnCheck integerGrams directData pair1839 1275 = true := by
  apply row_decoded_column integerGrams directData pair1839 pair1275
    1275 pair_query1275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1839 pair1275
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1839 pair1275
      37 63 22 54 0
      0 0 0 0
      pair_query1839.permutations pair_query1275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1839 pair1275
        1839 1275 81 2 10 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1839 pair_query1275
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 22 54 63
        67 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2501 ordered_query3681
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 54 22 63
        18 2 24 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2533 ordered_query1537
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0679 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 22 54 37
        18 2 16 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4243 ordered_query3655
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 54 22 37
        67 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4275 ordered_query1511
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1839_1563 :
    rowColumnCheck integerGrams directData pair1839 1563 = true := by
  apply row_decoded_column integerGrams directData pair1839 pair1563
    1563 pair_query1563.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1839 pair1563
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1839 pair1563
      37 63 29 55 0
      0 0 0 0
      pair_query1839.permutations pair_query1563.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1839 pair1563
        1839 1563 81 2 10 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1839 pair_query1563
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 29 55 63
        99 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2508 ordered_query3748
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 55 29 63
        50 2 24 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2534 ordered_query2006
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0679 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 29 55 37
        50 2 16 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4250 ordered_query3722
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 55 29 37
        99 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4276 ordered_query1980
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1839_1802 :
    rowColumnCheck integerGrams directData pair1839 1802 = true := by
  apply row_decoded_column integerGrams directData pair1839 pair1802
    1802 pair_query1802.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1839 pair1802
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1839 pair1802
      37 63 36 56 0
      0 0 0 0
      pair_query1839.permutations pair_query1802.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1839 pair1802
        1839 1802 81 2 10 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1839 pair_query1802
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 36 56 63
        97 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2515 ordered_query3815
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 56 36 63
        48 2 24 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2535 ordered_query2475
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0679 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 36 56 37
        48 2 16 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4257 ordered_query3789
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 56 36 37
        97 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4277 ordered_query2449
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1839_1839 :
    rowColumnCheck integerGrams directData pair1839 1839 = true := by
  apply row_decoded_column integerGrams directData pair1839 pair1839
    1839 pair_query1839.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1839 pair1839
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1839 pair1839
      37 63 37 63 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query1839.permutations pair_query1839.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1839 pair1839
        1839 1839 81 2 10 10 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1839 pair_query1839
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 63 63
        0 0 37 63 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2516 ordered_query4284
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 63 37 63
        81 2 20 20 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query2542 ordered_query2542
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 37 63 37
        81 2 25 25 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query4258 ordered_query4258
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 63 37 37
        0 0 63 37 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query4284 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4258 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_1839_1948 :
    rowColumnCheck integerGrams directData pair1839 1948 = true := by
  apply row_decoded_column integerGrams directData pair1839 pair1948
    1948 pair_query1948.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1839 pair1948
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1839 pair1948
      37 63 41 62 0
      0 0 0 0
      pair_query1839.permutations pair_query1948.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1839 pair1948
        1839 1948 81 2 10 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1839 pair_query1948
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 41 62 63
        4 1 7 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2520 ordered_query4217
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 62 41 63
        85 2 20 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2541 ordered_query2810
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 41 62 37
        85 2 27 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4262 ordered_query4191
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0781 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 62 41 37
        4 1 39 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4283 ordered_query2784
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1577 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
