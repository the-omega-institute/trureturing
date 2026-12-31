/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch035
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch035.coefficient_0310_0053
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Entries028Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0310_0053 :
    rowColumnCheck integerGrams directData pair0310 53 = true := by
  apply row_decoded_column integerGrams directData pair0310 pair0053
    53 pair_query0053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair0053
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0310 pair0053
      4 52 0 53 0
      0 0 0 0
      pair_query0310.permutations pair_query0053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0310 pair0053
        310 53 81 2 9 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0310 pair_query0053
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 0 53 52
        4 1 10 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0268 ordered_query3603
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 53 0 52
        85 2 8 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0321 ordered_query0052
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 0 53 4
        85 2 17 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3484 ordered_query3555
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 53 0 4
        4 1 28 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3537 ordered_query0004
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1120 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0310_0310 :
    rowColumnCheck integerGrams directData pair0310 310 = true := by
  apply row_decoded_column integerGrams directData pair0310 pair0310
    310 pair_query0310.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair0310
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0310 pair0310
      4 52 4 52 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0310.permutations pair_query0310.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0310 pair0310
        310 310 81 2 9 9 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0310 pair_query0310
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 52 52
        0 0 4 52 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query3536
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 52 4 52
        81 2 9 9 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0320 ordered_query0320
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 4 52 4
        81 2 18 18 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3488 ordered_query3488
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0522 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 52 4 4
        0 0 52 4 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3536 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3488 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0310_0551 :
    rowColumnCheck integerGrams directData pair0310 551 = true := by
  apply row_decoded_column integerGrams directData pair0310 pair0551
    551 pair_query0551.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair0551
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0310 pair0551
      4 52 8 51 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0310.permutations pair_query0551.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0310 pair0551
        310 551 81 2 9 8 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0310 pair_query0551
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 51 52
        64 1 30 38 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0276 ordered_query3469
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 8 52
        17 1 4 5 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query0588
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 8 51 4
        17 1 15 14 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3492 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 51 8 4
        64 1 28 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3535 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1140 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0310_0773 :
    rowColumnCheck integerGrams directData pair0310 773 = true := by
  apply row_decoded_column integerGrams directData pair0310 pair0773
    773 pair_query0773.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair0773
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0310 pair0773
      4 52 12 47 0
      0 0 0 0
      pair_query0310.permutations pair_query0773.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0310 pair0773
        310 773 81 2 9 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0310 pair_query0773
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 47 52
        68 1 20 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0280 ordered_query3201
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0808 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 47 12 52
        21 2 1 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0315 ordered_query0856
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 12 47 4
        21 2 18 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3496 ordered_query3153
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 47 12 4
        68 1 18 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3531 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0750 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0310_0828 :
    rowColumnCheck integerGrams directData pair0310 828 = true := by
  apply row_decoded_column integerGrams directData pair0310 pair0828
    828 pair_query0828.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair0828
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0310 pair0828
      4 52 13 48 0
      0 0 0 0
      pair_query0310.permutations pair_query0828.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0310 pair0828
        310 828 81 2 9 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0310 pair_query0828
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 13 48 52
        76 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0281 ordered_query3268
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 48 13 52
        29 3 1 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0316 ordered_query0923
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 13 48 4
        29 3 12 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3497 ordered_query3220
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 48 13 4
        76 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3532 ordered_query0875
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0310_0882 :
    rowColumnCheck integerGrams directData pair0310 882 = true := by
  apply row_decoded_column integerGrams directData pair0310 pair0882
    882 pair_query0882.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair0882
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0310 pair0882
      4 52 14 49 0
      0 0 0 0
      pair_query0310.permutations pair_query0882.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0310 pair0882
        310 882 81 2 9 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0310 pair_query0882
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 14 49 52
        204 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0282 ordered_query3335
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 49 14 52
        157 3 1 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0317 ordered_query0990
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 14 49 4
        157 3 12 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3498 ordered_query3287
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 49 14 4
        204 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3533 ordered_query0942
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0310_0935 :
    rowColumnCheck integerGrams directData pair0310 935 = true := by
  apply row_decoded_column integerGrams directData pair0310 pair0935
    935 pair_query0935.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair0935
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0310 pair0935
      4 52 15 50 0
      0 0 0 0
      pair_query0310.permutations pair_query0935.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0310 pair0935
        310 935 81 2 9 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0310 pair_query0935
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 15 50 52
        196 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0283 ordered_query3402
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 50 15 52
        149 3 1 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0318 ordered_query1057
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 15 50 4
        149 3 12 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3499 ordered_query3354
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 50 15 4
        196 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3534 ordered_query1009
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0310_1275 :
    rowColumnCheck integerGrams directData pair0310 1275 = true := by
  apply row_decoded_column integerGrams directData pair0310 pair1275
    1275 pair_query1275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair1275
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0310 pair1275
      4 52 22 54 0
      0 0 0 0
      pair_query0310.permutations pair_query1275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0310 pair1275
        310 1275 81 2 9 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0310 pair_query1275
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 22 54 52
        70 2 8 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0290 ordered_query3670
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 54 22 52
        23 3 0 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0322 ordered_query1526
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 22 54 4
        23 3 9 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3506 ordered_query3622
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 54 22 4
        70 2 6 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3538 ordered_query1478
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0310_1563 :
    rowColumnCheck integerGrams directData pair0310 1563 = true := by
  apply row_decoded_column integerGrams directData pair0310 pair1563
    1563 pair_query1563.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair1563
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0310 pair1563
      4 52 29 55 0
      0 0 0 0
      pair_query0310.permutations pair_query1563.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0310 pair1563
        310 1563 81 2 9 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0310 pair_query1563
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 29 55 52
        102 2 8 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0297 ordered_query3737
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 55 29 52
        55 3 0 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0323 ordered_query1995
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 29 55 4
        55 3 9 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3513 ordered_query3689
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 55 29 4
        102 2 6 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3539 ordered_query1947
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0310_1802 :
    rowColumnCheck integerGrams directData pair0310 1802 = true := by
  apply row_decoded_column integerGrams directData pair0310 pair1802
    1802 pair_query1802.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair1802
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0310 pair1802
      4 52 36 56 0
      0 0 0 0
      pair_query0310.permutations pair_query1802.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0310 pair1802
        310 1802 81 2 9 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0310 pair_query1802
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 36 56 52
        100 2 8 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0304 ordered_query3804
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 56 36 52
        53 3 0 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0324 ordered_query2464
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 36 56 4
        53 3 9 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3520 ordered_query3756
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 56 36 4
        100 2 6 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3540 ordered_query2416
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0310_1839 :
    rowColumnCheck integerGrams directData pair0310 1839 = true := by
  apply row_decoded_column integerGrams directData pair0310 pair1839
    1839 pair_query1839.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair1839
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0310 pair1839
      4 52 37 63 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0310.permutations pair_query1839.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0310 pair1839
        310 1839 81 2 9 10 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0310 pair_query1839
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 37 63 52
        5 2 1 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0305 ordered_query4273
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 63 37 52
        84 2 8 24 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0331 ordered_query2531
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 37 63 4
        84 2 21 19 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3521 ordered_query4225
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 63 37 4
        5 2 22 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3547 ordered_query2483
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0626 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_0310_1948 :
    rowColumnCheck integerGrams directData pair0310 1948 = true := by
  apply row_decoded_column integerGrams directData pair0310 pair1948
    1948 pair_query1948.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair1948
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0310 pair1948
      4 52 41 62 0
      0 0 0 0
      pair_query0310.permutations pair_query1948.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0310 pair1948
        310 1948 81 2 9 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0310 pair_query1948
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 62 52
        1 1 4 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query4206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 62 41 52
        80 2 9 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0330 ordered_query2799
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 41 62 4
        80 2 22 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3525 ordered_query4158
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0634 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 62 41 4
        1 1 25 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3546 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1014 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0310_1972 :
    rowColumnCheck integerGrams directData pair0310 1972 = true := by
  apply row_decoded_column integerGrams directData pair0310 pair1972
    1972 pair_query1972.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair1972
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0310 pair1972
      4 52 42 61 0
      0 0 0 0
      pair_query0310.permutations pair_query1972.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0310 pair1972
        310 1972 81 2 9 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0310 pair_query1972
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 42 61 52
        65 2 9 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0310 ordered_query4139
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 42 52
        16 1 4 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query2866
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 42 61 4
        16 1 25 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3526 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 61 42 4
        65 2 22 18 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3545 ordered_query2818
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0634 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0310_1992 :
    rowColumnCheck integerGrams directData pair0310 1992 = true := by
  apply row_decoded_column integerGrams directData pair0310 pair1992
    1992 pair_query1992.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair1992
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0310 pair1992
      4 52 43 57 (-181455657647865285794310501300)
      34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675
      pair_query0310.permutations pair_query1992.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0310 pair1992
        310 1992 81 2 9 11 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0310 pair_query1992
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 43 57 52
        69 2 8 24 28
        (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0311 ordered_query3871
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 57 43 52
        20 2 1 27 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0325 ordered_query2933
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 43 57 4
        20 2 22 10 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3527 ordered_query3823
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0626 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 57 43 4
        69 2 21 19 28
        1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3541 ordered_query2885
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
  · exact scalar030_01

theorem coefficient_0311_0052 :
    rowColumnCheck integerGrams directData pair0311 52 = true := by
  apply row_decoded_column integerGrams directData pair0311 pair0052
    52 pair_query0052.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair0052
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0311 pair0052
      4 53 0 52 0
      0 0 0 0
      pair_query0311.permutations pair_query0052.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0311 pair0052
        311 52 85 2 8 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0311 pair_query0052
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 0 52 53
        4 1 10 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0268 ordered_query3537
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0428 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 52 0 53
        81 2 9 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0320 ordered_query0053
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 0 52 4
        81 2 17 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3551 ordered_query3488
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 52 0 4
        4 1 38 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3603 ordered_query0004
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1520 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0311_0311 :
    rowColumnCheck integerGrams directData pair0311 311 = true := by
  apply row_decoded_column integerGrams directData pair0311 pair0311
    311 pair_query0311.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair0311
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0311 pair0311
      4 53 4 53 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0311.permutations pair_query0311.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0311 pair0311
        311 311 85 2 8 8 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0311 pair_query0311
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 53 53
        0 0 4 53 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query3604
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 53 4 53
        85 2 8 8 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0321 ordered_query0321
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 4 53 4
        85 2 19 19 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3555 ordered_query3555
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 53 4 4
        0 0 53 4 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3604 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3555 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0311_0547 :
    rowColumnCheck integerGrams directData pair0311 547 = true := by
  apply row_decoded_column integerGrams directData pair0311 pair0547
    547 pair_query0547.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair0547
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0311 pair0547
      4 53 8 47 0
      0 0 0 0
      pair_query0311.permutations pair_query0547.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0311 pair0547
        311 547 85 2 8 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0311 pair_query0547
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 47 53
        64 1 30 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0276 ordered_query3202
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 47 8 53
        21 2 1 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0315 ordered_query0589
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 8 47 4
        21 2 19 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3559 ordered_query3153
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 47 8 4
        64 1 18 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3598 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0740 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0311_0606 :
    rowColumnCheck integerGrams directData pair0311 606 = true := by
  apply row_decoded_column integerGrams directData pair0311 pair0606
    606 pair_query0606.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair0606
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0311 pair0606
      4 53 9 48 0
      0 0 0 0
      pair_query0311.permutations pair_query0606.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0311 pair0606
        311 606 85 2 8 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0311 pair_query0606
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 9 48 53
        72 2 24 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0277 ordered_query3269
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 48 9 53
        29 3 1 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0316 ordered_query0656
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 9 48 4
        29 3 13 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3560 ordered_query3220
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 48 9 4
        72 2 15 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3599 ordered_query0607
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0311_0664 :
    rowColumnCheck integerGrams directData pair0311 664 = true := by
  apply row_decoded_column integerGrams directData pair0311 pair0664
    664 pair_query0664.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair0664
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0311 pair0664
      4 53 10 49 0
      0 0 0 0
      pair_query0311.permutations pair_query0664.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0311 pair0664
        311 664 85 2 8 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0311 pair_query0664
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 10 49 53
        200 2 24 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0278 ordered_query3336
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 49 10 53
        157 3 1 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0317 ordered_query0723
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 10 49 4
        157 3 13 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3561 ordered_query3287
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 49 10 4
        200 2 15 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3600 ordered_query0674
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
