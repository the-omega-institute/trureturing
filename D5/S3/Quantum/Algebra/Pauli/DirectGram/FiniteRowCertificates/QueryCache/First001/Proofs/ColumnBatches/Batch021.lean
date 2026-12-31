/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First001/Proofs/ColumnBatches/Batch021
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First001/Proofs/ColumnBatches/Batch021.coefficient_0091_1905
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Entries001Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Entries001Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Entries001Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Ordered001Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Ordered002Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.MapsAndSupport020
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.MapsAndSupport021
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Entries025Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Entries028Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0091_1905 :
    rowColumnCheck integerGrams directData pair0091 1905 = true := by
  apply row_decoded_column integerGrams directData pair0091 pair1905
    1905 pair_query1905.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0091 pair1905
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0091 pair1905
      1 25 40 45 0
      0 0 0 0
      pair_query0091.permutations pair_query1905.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0091 pair1905
        91 1905 162 2 9 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0091 pair_query1905
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 40 45 25
        137 2 8 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0107 ordered_query3040
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 45 40 25
        43 3 0 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0112 ordered_query2705
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 40 45 1
        43 3 3 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1715 ordered_query3016
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 45 40 1
        137 2 6 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1720 ordered_query2681
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0091_2130 :
    rowColumnCheck integerGrams directData pair0091 2130 = true := by
  apply row_decoded_column integerGrams directData pair0091 pair2130
    2130 pair_query2130.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0091 pair2130
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0091 pair2130
      1 25 50 55 0
      0 0 0 0
      pair_query0091.permutations pair_query2130.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0091 pair2130
        91 2130 162 2 9 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0091 pair_query2130
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 50 55 25
        153 2 8 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0117 ordered_query3710
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 55 50 25
        59 3 0 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0122 ordered_query3375
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 50 55 1
        59 3 3 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1725 ordered_query3686
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 55 50 1
        153 2 6 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1730 ordered_query3351
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0091_2255 :
    rowColumnCheck integerGrams directData pair0091 2255 = true := by
  apply row_decoded_column integerGrams directData pair0091 pair2255
    2255 pair_query2255.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0091 pair2255
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0091 pair2255
      1 25 60 65 0
      0 0 0 0
      pair_query0091.permutations pair_query2255.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0091 pair2255
        91 2255 162 2 9 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0091 pair_query2255
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 60 65 25
        152 2 8 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0127 ordered_query4380
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 65 60 25
        58 3 0 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0132 ordered_query4045
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 60 65 1
        58 3 3 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1735 ordered_query4356
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 65 60 1
        152 2 6 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1740 ordered_query4021
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0092_0025 :
    rowColumnCheck integerGrams directData pair0092 25 = true := by
  apply row_decoded_column integerGrams directData pair0092 pair0025
    25 pair_query0025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0092 pair0025
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0092 pair0025
      1 26 0 25 0
      0 0 0 0
      pair_query0092.permutations pair_query0025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0092 pair0025
        92 25 170 2 8 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0092 pair_query0025
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 0 25 26
        8 1 10 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0067 ordered_query1701
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0425 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 25 0 26
        162 2 9 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0092 ordered_query0026
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 0 25 1
        162 2 17 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1742 ordered_query1676
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 25 0 1
        8 1 35 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1767 ordered_query0001
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1400 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0092_0092 :
    rowColumnCheck integerGrams directData pair0092 92 = true := by
  apply row_decoded_column integerGrams directData pair0092 pair0092
    92 pair_query0092.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0092 pair0092
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0092 pair0092
      1 26 1 26 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0092.permutations pair_query0092.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0092 pair0092
        92 92 170 2 8 8 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0092 pair_query0092
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 1 26 26
        0 0 1 26 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0068 ordered_query1768
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 26 1 26
        170 2 8 8 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0093 ordered_query0093
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 1 26 1
        170 2 19 19 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query1743 ordered_query1743
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 26 1 1
        0 0 26 1 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1768 ordered_query0068
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1743 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0092_0154 :
    rowColumnCheck integerGrams directData pair0092 154 = true := by
  apply row_decoded_column integerGrams directData pair0092 pair0154
    154 pair_query0154.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0092 pair0154
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0092 pair0154
      1 26 2 23 0
      0 0 0 0
      pair_query0092.permutations pair_query0154.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0092 pair0154
        92 154 170 2 8 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0092 pair_query0154
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 2 23 26
        128 1 30 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0069 ordered_query1567
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 23 2 26
        42 2 1 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0090 ordered_query0160
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 2 23 1
        42 2 19 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1744 ordered_query1542
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 23 2 1
        128 1 15 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1765 ordered_query0135
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0620 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0092_0219 :
    rowColumnCheck integerGrams directData pair0092 219 = true := by
  apply row_decoded_column integerGrams directData pair0092 pair0219
    219 pair_query0219.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0092 pair0219
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0092 pair0219
      1 26 3 24 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0092.permutations pair_query0219.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0092 pair0219
        92 219 170 2 8 9 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0092 pair_query0219
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 3 24 26
        136 1 20 25 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0070 ordered_query1634
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0825 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 24 3 26
        34 1 1 3 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0091 ordered_query0227
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 3 24 1
        34 1 13 11 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query1745 ordered_query1609
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 24 3 1
        136 1 35 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1766 ordered_query0202
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1430 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0092_0408 :
    rowColumnCheck integerGrams directData pair0092 408 = true := by
  apply row_decoded_column integerGrams directData pair0092 pair0408
    408 pair_query0408.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0092 pair0408
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0092 pair0408
      1 26 6 27 0
      0 0 0 0
      pair_query0092.permutations pair_query0408.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0092 pair0408
        92 408 170 2 8 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0092 pair_query0408
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 6 27 26
        132 2 9 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0073 ordered_query1835
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 27 6 26
        46 3 0 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0094 ordered_query0428
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 6 27 1
        46 3 10 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1748 ordered_query1810
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 27 6 1
        132 2 3 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1769 ordered_query0403
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0102 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0092_0643 :
    rowColumnCheck integerGrams directData pair0092 643 = true := by
  apply row_decoded_column integerGrams directData pair0092 pair0643
    643 pair_query0643.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0092 pair0643
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0092 pair0643
      1 26 10 28 0
      0 0 0 0
      pair_query0092.permutations pair_query0643.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0092 pair0643
        92 643 170 2 8 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0092 pair_query0643
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 10 28 26
        196 2 9 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0077 ordered_query1902
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 28 10 26
        110 3 0 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0095 ordered_query0696
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 10 28 1
        110 3 10 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1752 ordered_query1877
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 28 10 1
        196 2 3 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1770 ordered_query0671
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0102 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0092_0862 :
    rowColumnCheck integerGrams directData pair0092 862 = true := by
  apply row_decoded_column integerGrams directData pair0092 pair0862
    862 pair_query0862.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0092 pair0862
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0092 pair0862
      1 26 14 29 0
      0 0 0 0
      pair_query0092.permutations pair_query0862.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0092 pair0862
        92 862 170 2 8 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0092 pair_query0862
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 14 29 26
        192 2 9 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0081 ordered_query1969
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 29 14 26
        106 3 0 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0096 ordered_query0964
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 14 29 1
        106 3 10 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1756 ordered_query1944
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 29 14 1
        192 2 3 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1771 ordered_query0939
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0102 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0092_0968 :
    rowColumnCheck integerGrams directData pair0092 968 = true := by
  apply row_decoded_column integerGrams directData pair0092 pair0968
    968 pair_query0968.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0092 pair0968
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0092 pair0968
      1 26 16 32 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0092.permutations pair_query0968.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0092 pair0968
        92 968 170 2 8 10 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0092 pair_query0968
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 16 32 26
        10 2 1 26 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0083 ordered_query2170
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 32 16 26
        160 2 9 24 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0099 ordered_query1098
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 16 32 1
        160 2 21 18 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query1758 ordered_query2145
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0606 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 32 16 1
        10 2 23 10 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1774 ordered_query1073
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0654 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0092_1019 :
    rowColumnCheck integerGrams directData pair0092 1019 = true := by
  apply row_decoded_column integerGrams directData pair0092 pair1019
    1019 pair_query1019.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0092 pair1019
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0092 pair1019
      1 26 17 33 0
      0 0 0 0
      pair_query0092.permutations pair_query1019.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0092 pair1019
        92 1019 170 2 8 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0092 pair_query1019
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 17 33 26
        2 1 1 33 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0084 ordered_query2237
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 33 17 26
        168 2 8 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0100 ordered_query1165
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 17 33 1
        168 2 23 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1759 ordered_query2212
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 33 17 1
        2 1 23 11 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1775 ordered_query1140
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0931 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0092_1065 :
    rowColumnCheck integerGrams directData pair0092 1065 = true := by
  apply row_decoded_column integerGrams directData pair0092 pair1065
    1065 pair_query1065.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0092 pair1065
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0092 pair1065
      1 26 18 30 181455657647865285794310501300
      (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675)
      pair_query0092.permutations pair_query1065.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0092 pair1065
        92 1065 170 2 8 11 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0092 pair_query1065
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 18 30 26
        130 2 9 24 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0085 ordered_query2036
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 30 18 26
        40 2 1 26 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0097 ordered_query1232
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 18 30 1
        40 2 23 10 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1760 ordered_query2011
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0654 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 30 18 1
        130 2 21 18 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query1772 ordered_query1207
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0606 (by decide +kernel))
  · exact scalar030_00

theorem coefficient_0092_1114 :
    rowColumnCheck integerGrams directData pair0092 1114 = true := by
  apply row_decoded_column integerGrams directData pair0092 pair1114
    1114 pair_query1114.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0092 pair1114
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0092 pair1114
      1 26 19 31 0
      0 0 0 0
      pair_query0092.permutations pair_query1114.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0092 pair1114
        92 1114 170 2 8 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0092 pair_query1114
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 19 31 26
        138 2 8 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0086 ordered_query2103
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 31 19 26
        32 1 1 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0098 ordered_query1299
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 19 31 1
        32 1 23 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1761 ordered_query2078
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0931 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 31 19 1
        138 2 23 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1773 ordered_query1274
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0092_1878 :
    rowColumnCheck integerGrams directData pair0092 1878 = true := by
  apply row_decoded_column integerGrams directData pair0092 pair1878
    1878 pair_query1878.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0092 pair1878
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0092 pair1878
      1 26 39 45 0
      0 0 0 0
      pair_query0092.permutations pair_query1878.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0092 pair1878
        92 1878 170 2 8 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0092 pair_query1878
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 39 45 26
        129 2 9 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0106 ordered_query3041
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 45 39 26
        43 3 0 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0112 ordered_query2639
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 39 45 1
        43 3 4 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1781 ordered_query3016
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 45 39 1
        129 2 6 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1787 ordered_query2614
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0186 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0092_2113 :
    rowColumnCheck integerGrams directData pair0092 2113 = true := by
  apply row_decoded_column integerGrams directData pair0092 pair2113
    2113 pair_query2113.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0092 pair2113
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0092 pair2113
      1 26 49 55 0
      0 0 0 0
      pair_query0092.permutations pair_query2113.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0092 pair2113
        92 2113 170 2 8 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0092 pair_query2113
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 49 55 26
        145 2 9 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0116 ordered_query3711
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 55 49 26
        59 3 0 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0122 ordered_query3309
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 49 55 1
        59 3 4 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1791 ordered_query3686
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 55 49 1
        145 2 6 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1797 ordered_query3284
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0186 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0092_2248 :
    rowColumnCheck integerGrams directData pair0092 2248 = true := by
  apply row_decoded_column integerGrams directData pair0092 pair2248
    2248 pair_query2248.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0092 pair2248
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0092 pair2248
      1 26 59 65 0
      0 0 0 0
      pair_query0092.permutations pair_query2248.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0092 pair2248
        92 2248 170 2 8 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0092 pair_query2248
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 59 65 26
        144 2 9 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0126 ordered_query4381
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 65 59 26
        58 3 0 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0132 ordered_query3979
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 59 65 1
        58 3 4 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1801 ordered_query4356
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 65 59 1
        144 2 6 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1807 ordered_query3954
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0186 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0093_0093 :
    rowColumnCheck integerGrams directData pair0093 93 = true := by
  apply row_decoded_column integerGrams directData pair0093 pair0093
    93 pair_query0093.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0093 pair0093
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0093 pair0093
      1 27 1 27 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0093.permutations pair_query0093.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0093 pair0093
        93 93 46 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0093 pair_query0093
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 1 27 27
        0 0 1 27 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0068 ordered_query1836
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 27 1 27
        46 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0094 ordered_query0094
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 1 27 1
        46 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1810 ordered_query1810
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 27 1 1
        0 0 27 1 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1836 ordered_query0068
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1810 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0093_0282 :
    rowColumnCheck integerGrams directData pair0093 282 = true := by
  apply row_decoded_column integerGrams directData pair0093 pair0282
    282 pair_query0282.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0093 pair0282
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0093 pair0282
      1 27 4 24 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0093.permutations pair_query0282.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0093 pair0282
        93 282 46 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0093 pair_query0282
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 4 24 27
        12 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0071 ordered_query1635
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 24 4 27
        34 1 1 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0091 ordered_query0295
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 4 24 1
        34 1 14 11 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1813 ordered_query1609
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0571 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 24 4 1
        12 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1833 ordered_query0269
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
  · exact scalar030_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
