/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First016/ColumnBatches/Batch029
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First016/ColumnBatches/Batch029.coefficient_0990_0990
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0990_0990 :
    rowColumnCheck integerGrams directData pair0990 990 = true := by
  apply row_decoded_column integerGrams directData pair0990 pair0990
    990 pair_query0990.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0990 pair0990
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0990 pair0990
      16 54 16 54 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0990.permutations pair_query0990.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0990 pair0990
        990 990 17 1 7 7 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0990 pair_query0990
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 16 54 54
        0 0 16 54 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query1088 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 54 16 54
        17 1 7 7 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query1126 ordered_query1126
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 16 54 16
        17 1 17 17 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query3634 ordered_query3634
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 16 16
        0 0 54 16 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query3672 ordered_query1088
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3634 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_0990_1320 :
    rowColumnCheck integerGrams directData pair0990 1320 = true := by
  apply row_decoded_column integerGrams directData pair0990 pair1320
    1320 pair_query1320.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0990 pair1320
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0990 pair1320
      16 54 23 55 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0990.permutations pair_query1320.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0990 pair1320
        990 1320 17 1 7 8 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0990 pair_query1320
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 23 55 54
        32 1 30 28 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1095 ordered_query3739
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 55 23 54
        49 2 9 8 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query1127 ordered_query1595
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 23 55 16
        49 2 19 18 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3641 ordered_query3701
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 55 23 16
        32 1 38 20 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3673 ordered_query1557
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1540 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0990_1601 :
    rowColumnCheck integerGrams directData pair0990 1601 = true := by
  apply row_decoded_column integerGrams directData pair0990 pair1601
    1601 pair_query1601.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0990 pair1601
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0990 pair1601
      16 54 30 56 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0990.permutations pair_query1601.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0990 pair1601
        990 1601 17 1 7 9 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0990 pair_query1601
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 30 56 54
        34 1 20 38 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1102 ordered_query3806
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0838 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 56 30 54
        51 2 8 9 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query1128 ordered_query2064
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 30 56 16
        51 2 18 19 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3648 ordered_query3768
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 56 30 16
        34 1 28 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3674 ordered_query2026
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1150 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0990_1833 :
    rowColumnCheck integerGrams directData pair0990 1833 = true := by
  apply row_decoded_column integerGrams directData pair0990 pair1833
    1833 pair_query1833.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0990 pair1833
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0990 pair1833
      16 54 37 57 0
      0 0 0 0
      pair_query0990.permutations pair_query1833.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0990 pair1833
        990 1833 17 1 7 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0990 pair_query1833
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 37 57 54
        3 2 1 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1109 ordered_query3873
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 57 37 54
        18 2 1 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1129 ordered_query2533
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 37 57 16
        18 2 21 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3655 ordered_query3835
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 57 37 16
        3 2 21 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3675 ordered_query2495
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0990_1863 :
    rowColumnCheck integerGrams directData pair0990 1863 = true := by
  apply row_decoded_column integerGrams directData pair0990 pair1863
    1863 pair_query1863.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0990 pair1863
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0990 pair1863
      16 54 38 58 0
      0 0 0 0
      pair_query0990.permutations pair_query1863.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0990 pair1863
        990 1863 17 1 7 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0990 pair_query1863
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 38 58 54
        11 3 1 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1110 ordered_query3940
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 58 38 54
        26 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1130 ordered_query2600
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 38 58 16
        26 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3656 ordered_query3902
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 58 38 16
        11 3 15 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3676 ordered_query2562
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0990_1892 :
    rowColumnCheck integerGrams directData pair0990 1892 = true := by
  apply row_decoded_column integerGrams directData pair0990 pair1892
    1892 pair_query1892.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0990 pair1892
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0990 pair1892
      16 54 39 59 0
      0 0 0 0
      pair_query0990.permutations pair_query1892.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0990 pair1892
        990 1892 17 1 7 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0990 pair_query1892
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 39 59 54
        139 3 1 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1111 ordered_query4007
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 59 39 54
        154 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1131 ordered_query2667
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 39 59 16
        154 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3657 ordered_query3969
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 59 39 16
        139 3 15 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3677 ordered_query2629
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0990_1920 :
    rowColumnCheck integerGrams directData pair0990 1920 = true := by
  apply row_decoded_column integerGrams directData pair0990 pair1920
    1920 pair_query1920.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0990 pair1920
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0990 pair1920
      16 54 40 60 0
      0 0 0 0
      pair_query0990.permutations pair_query1920.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0990 pair1920
        990 1920 17 1 7 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0990 pair_query1920
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 40 60 54
        131 3 1 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1112 ordered_query4074
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 60 40 54
        146 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1132 ordered_query2734
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 40 60 16
        146 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3658 ordered_query4036
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 60 40 16
        131 3 15 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3678 ordered_query2696
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0990_1947 :
    rowColumnCheck integerGrams directData pair0990 1947 = true := by
  apply row_decoded_column integerGrams directData pair0990 pair1947
    1947 pair_query1947.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0990 pair1947
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0990 pair1947
      16 54 41 61 0
      0 0 0 0
      pair_query0990.permutations pair_query1947.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0990 pair1947
        990 1947 17 1 7 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0990 pair_query1947
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 41 61 54
        7 3 1 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1113 ordered_query4141
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 61 41 54
        22 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1133 ordered_query2801
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 41 61 16
        22 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3659 ordered_query4103
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 61 41 16
        7 3 15 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3679 ordered_query2763
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0990_1973 :
    rowColumnCheck integerGrams directData pair0990 1973 = true := by
  apply row_decoded_column integerGrams directData pair0990 pair1973
    1973 pair_query1973.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0990 pair1973
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0990 pair1973
      16 54 42 62 0
      0 0 0 0
      pair_query0990.permutations pair_query1973.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0990 pair1973
        990 1973 17 1 7 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0990 pair_query1973
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 42 62 54
        71 3 1 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1114 ordered_query4208
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 62 42 54
        86 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1134 ordered_query2868
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 42 62 16
        86 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3660 ordered_query4170
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 62 42 16
        71 3 15 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3680 ordered_query2830
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0990_1998 :
    rowColumnCheck integerGrams directData pair0990 1998 = true := by
  apply row_decoded_column integerGrams directData pair0990 pair1998
    1998 pair_query1998.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0990 pair1998
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0990 pair1998
      16 54 43 63 0
      0 0 0 0
      pair_query0990.permutations pair_query1998.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0990 pair1998
        990 1998 17 1 7 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0990 pair_query1998
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 43 63 54
        67 3 1 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1115 ordered_query4275
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 63 43 54
        82 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1135 ordered_query2935
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 43 63 16
        82 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3661 ordered_query4237
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 63 43 16
        67 3 15 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3681 ordered_query2897
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0990_2022 :
    rowColumnCheck integerGrams directData pair0990 2022 = true := by
  apply row_decoded_column integerGrams directData pair0990 pair2022
    2022 pair_query2022.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0990 pair2022
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0990 pair2022
      16 54 44 64 0
      0 0 0 0
      pair_query0990.permutations pair_query2022.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0990 pair2022
        990 2022 17 1 7 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0990 pair_query2022
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 44 64 54
        1 1 7 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1116 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 64 44 54
        16 1 7 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1136 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 64 16
        16 1 27 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3662 ordered_query4304
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 44 16
        1 1 27 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3682 ordered_query2964
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1097 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0990_2045 :
    rowColumnCheck integerGrams directData pair0990 2045 = true := by
  apply row_decoded_column integerGrams directData pair0990 pair2045
    2045 pair_query2045.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0990 pair2045
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0990 pair2045
      16 54 45 65 0
      0 0 0 0
      pair_query0990.permutations pair_query2045.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0990 pair2045
        990 2045 17 1 7 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0990 pair_query2045
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 45 65 54
        33 2 9 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1117 ordered_query4409
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 65 45 54
        48 2 9 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1137 ordered_query3069
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 45 65 16
        48 2 23 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3663 ordered_query4371
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0662 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 65 45 16
        33 2 23 18 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3683 ordered_query3031
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0662 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0990_2067 :
    rowColumnCheck integerGrams directData pair0990 2067 = true := by
  apply row_decoded_column integerGrams directData pair0990 pair2067
    2067 pair_query2067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0990 pair2067
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0990 pair2067
      16 54 46 66 0
      0 0 0 0
      pair_query0990.permutations pair_query2067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0990 pair2067
        990 2067 17 1 7 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0990 pair_query2067
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 46 66 54
        35 2 8 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1118 ordered_query4476
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 66 46 54
        50 2 8 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1138 ordered_query3136
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 46 66 16
        50 2 22 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3664 ordered_query4438
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 66 46 16
        35 2 22 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3684 ordered_query3098
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0991_0056 :
    rowColumnCheck integerGrams directData pair0991 56 = true := by
  apply row_decoded_column integerGrams directData pair0991 pair0056
    56 pair_query0056.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0991 pair0056
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0991 pair0056
      16 55 0 56 0
      0 0 0 0
      pair_query0991.permutations pair_query0056.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0991 pair0056
        991 56 49 2 9 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0991 pair_query0056
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 0 56 55
        2 1 10 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1072 ordered_query3807
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 56 0 55
        51 2 8 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1128 ordered_query0055
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 0 56 16
        51 2 17 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3685 ordered_query3768
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 56 0 16
        2 1 28 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3741 ordered_query0016
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1120 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0991_0991 :
    rowColumnCheck integerGrams directData pair0991 991 = true := by
  apply row_decoded_column integerGrams directData pair0991 pair0991
    991 pair_query0991.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0991 pair0991
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0991 pair0991
      16 55 16 55 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0991.permutations pair_query0991.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0991 pair0991
        991 991 49 2 9 9 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0991 pair_query0991
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 16 55 55
        0 0 16 55 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1088 ordered_query3740
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 55 16 55
        49 2 9 9 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query1127 ordered_query1127
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 16 55 16
        49 2 18 18 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3701 ordered_query3701
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0522 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 55 16 16
        0 0 55 16 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3740 ordered_query1088
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3701 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0991_1319 :
    rowColumnCheck integerGrams directData pair0991 1319 = true := by
  apply row_decoded_column integerGrams directData pair0991 pair1319
    1319 pair_query1319.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0991 pair1319
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0991 pair1319
      16 55 23 54 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0991.permutations pair_query1319.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0991 pair1319
        991 1319 49 2 9 8 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0991 pair_query1319
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 23 54 55
        32 1 30 38 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1095 ordered_query3673
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 54 23 55
        17 1 7 8 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query1126 ordered_query1596
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 23 54 16
        17 1 18 17 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3708 ordered_query3634
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0737 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 54 23 16
        32 1 28 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3739 ordered_query1557
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1140 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0991_1592 :
    rowColumnCheck integerGrams directData pair0991 1592 = true := by
  apply row_decoded_column integerGrams directData pair0991 pair1592
    1592 pair_query1592.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0991 pair1592
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0991 pair1592
      16 55 30 47 0
      0 0 0 0
      pair_query0991.permutations pair_query1592.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0991 pair1592
        991 1592 49 2 9 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0991 pair_query1592
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 30 47 55
        34 1 20 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1102 ordered_query3204
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0808 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 47 30 55
        19 2 1 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1119 ordered_query2065
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 30 47 16
        19 2 18 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3715 ordered_query3165
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 47 30 16
        34 1 18 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3732 ordered_query2026
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0750 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0991_1629 :
    rowColumnCheck integerGrams directData pair0991 1629 = true := by
  apply row_decoded_column integerGrams directData pair0991 pair1629
    1629 pair_query1629.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0991 pair1629
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0991 pair1629
      16 55 31 48 0
      0 0 0 0
      pair_query0991.permutations pair_query1629.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0991 pair1629
        991 1629 49 2 9 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0991 pair_query1629
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 31 48 55
        42 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1103 ordered_query3271
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 48 31 55
        27 3 1 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1120 ordered_query2132
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 31 48 16
        27 3 12 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3716 ordered_query3232
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 48 31 16
        42 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3733 ordered_query2093
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0991_1665 :
    rowColumnCheck integerGrams directData pair0991 1665 = true := by
  apply row_decoded_column integerGrams directData pair0991 pair1665
    1665 pair_query1665.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0991 pair1665
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0991 pair1665
      16 55 32 49 0
      0 0 0 0
      pair_query0991.permutations pair_query1665.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0991 pair1665
        991 1665 49 2 9 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0991 pair_query1665
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 32 49 55
        170 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1104 ordered_query3338
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 49 32 55
        155 3 1 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1121 ordered_query2199
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 32 49 16
        155 3 12 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3717 ordered_query3299
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 49 32 16
        170 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3734 ordered_query2160
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
