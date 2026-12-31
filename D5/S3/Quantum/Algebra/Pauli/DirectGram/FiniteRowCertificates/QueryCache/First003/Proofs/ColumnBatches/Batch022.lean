/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch022
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch022.coefficient_0226_0226
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Entries011Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Entries026Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0226_0226 :
    rowColumnCheck integerGrams directData pair0226 226 = true := by
  apply row_decoded_column integerGrams directData pair0226 pair0226
    226 pair_query0226.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0226 pair0226
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0226 pair0226
      3 31 3 31 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0226.permutations pair_query0226.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0226 pair0226
        226 226 168 2 9 9 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0226 pair_query0226
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 31 31
        0 0 3 31 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query2108
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 31 3 31
        168 2 9 9 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0232 ordered_query0232
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 3 31 3
        168 2 18 18 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query2080 ordered_query2080
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0522 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 31 3 3
        0 0 31 3 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2108 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2080 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0226_0415 :
    rowColumnCheck integerGrams directData pair0226 415 = true := by
  apply row_decoded_column integerGrams directData pair0226 pair0415
    415 pair_query0415.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0226 pair0415
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0226 pair0415
      3 31 6 34 0
      0 0 0 0
      pair_query0226.permutations pair_query0415.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0226 pair0415
        226 415 168 2 9 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0226 pair_query0415
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 6 34 31
        12 2 9 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0207 ordered_query2309
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 34 6 31
        164 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0235 ordered_query0433
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 6 34 3
        164 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2083 ordered_query2281
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 34 6 3
        12 2 4 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2111 ordered_query0405
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0130 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0226_0650 :
    rowColumnCheck integerGrams directData pair0226 650 = true := by
  apply row_decoded_column integerGrams directData pair0226 pair0650
    650 pair_query0650.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0226 pair0650
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0226 pair0650
      3 31 10 35 0
      0 0 0 0
      pair_query0226.permutations pair_query0650.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0226 pair0650
        226 650 168 2 9 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0226 pair_query0650
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 10 35 31
        76 2 9 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0211 ordered_query2376
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 35 10 31
        228 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0236 ordered_query0701
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 10 35 3
        228 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2087 ordered_query2348
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 35 10 3
        76 2 4 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2112 ordered_query0673
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0130 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0226_0869 :
    rowColumnCheck integerGrams directData pair0226 869 = true := by
  apply row_decoded_column integerGrams directData pair0226 pair0869
    869 pair_query0869.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0226 pair0869
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0226 pair0869
      3 31 14 36 0
      0 0 0 0
      pair_query0226.permutations pair_query0869.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0226 pair0869
        226 869 168 2 9 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0226 pair_query0869
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 14 36 31
        72 2 9 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0215 ordered_query2443
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 36 14 31
        224 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0237 ordered_query0969
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 14 36 3
        224 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2091 ordered_query2415
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 36 14 3
        72 2 4 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2113 ordered_query0941
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0130 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0226_0961 :
    rowColumnCheck integerGrams directData pair0226 961 = true := by
  apply row_decoded_column integerGrams directData pair0226 pair0961
    961 pair_query0961.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0226 pair0961
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0226 pair0961
      3 31 16 25 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0226.permutations pair_query0961.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0226 pair0961
        226 961 168 2 9 11 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0226 pair_query0961
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 16 25 31
        130 2 1 22 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0217 ordered_query1706
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 25 16 31
        42 2 9 20 28
        1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0226 ordered_query1103
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 16 25 3
        42 2 25 18 28
        (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query2093 ordered_query1678
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0718 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 25 16 3
        130 2 27 10 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2102 ordered_query1075
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0766 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0226_1012 :
    rowColumnCheck integerGrams directData pair0226 1012 = true := by
  apply row_decoded_column integerGrams directData pair0226 pair1012
    1012 pair_query1012.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0226 pair1012
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0226 pair1012
      3 31 17 26 0
      0 0 0 0
      pair_query0226.permutations pair_query1012.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0226 pair1012
        226 1012 168 2 9 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0226 pair_query1012
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 17 26 31
        138 2 9 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0218 ordered_query1773
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 26 17 31
        34 1 3 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0227 ordered_query1170
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 17 26 3
        34 1 31 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2094 ordered_query1745
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 26 17 3
        138 2 26 18 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2103 ordered_query1142
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0746 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0226_1058 :
    rowColumnCheck integerGrams directData pair0226 1058 = true := by
  apply row_decoded_column integerGrams directData pair0226 pair1058
    1058 pair_query1058.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0226 pair1058
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0226 pair1058
      3 31 18 23 181455657647865285794310501300
      (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675)
      pair_query0226.permutations pair_query1058.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0226 pair1058
        226 1058 168 2 9 10 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0226 pair_query1058
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 18 23 31
        10 2 9 20 28
        1 1 (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0219 ordered_query1572
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 23 18 31
        162 2 1 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0224 ordered_query1237
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 18 23 3
        162 2 27 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2095 ordered_query1544
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0766 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 23 18 3
        10 2 25 18 28
        1 1 (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query2100 ordered_query1209
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0718 (by decide +kernel))
  · exact scalar030_00

theorem coefficient_0226_1107 :
    rowColumnCheck integerGrams directData pair0226 1107 = true := by
  apply row_decoded_column integerGrams directData pair0226 pair1107
    1107 pair_query1107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0226 pair1107
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0226 pair1107
      3 31 19 24 0
      0 0 0 0
      pair_query0226.permutations pair_query1107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0226 pair1107
        226 1107 168 2 9 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0226 pair_query1107
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 19 24 31
        2 1 3 21 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0220 ordered_query1639
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 24 19 31
        170 2 9 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0225 ordered_query1304
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 19 24 3
        170 2 26 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2096 ordered_query1611
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0746 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 24 19 3
        2 1 31 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2101 ordered_query1276
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1253 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0226_1879 :
    rowColumnCheck integerGrams directData pair0226 1879 = true := by
  apply row_decoded_column integerGrams directData pair0226 pair1879
    1879 pair_query1879.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0226 pair1879
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0226 pair1879
      3 31 39 46 0
      0 0 0 0
      pair_query0226.permutations pair_query1879.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0226 pair1879
        226 1879 168 2 9 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0226 pair_query1879
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 39 46 31
        9 2 9 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0240 ordered_query3113
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 46 39 31
        161 3 0 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0247 ordered_query2644
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 39 46 3
        161 3 4 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2116 ordered_query3085
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 46 39 3
        9 2 7 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2123 ordered_query2616
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0226_2114 :
    rowColumnCheck integerGrams directData pair0226 2114 = true := by
  apply row_decoded_column integerGrams directData pair0226 pair2114
    2114 pair_query2114.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0226 pair2114
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0226 pair2114
      3 31 49 56 0
      0 0 0 0
      pair_query0226.permutations pair_query2114.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0226 pair2114
        226 2114 168 2 9 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0226 pair_query2114
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 49 56 31
        25 2 9 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0250 ordered_query3783
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 56 49 31
        177 3 0 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0257 ordered_query3314
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 49 56 3
        177 3 4 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2126 ordered_query3755
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 56 49 3
        25 2 7 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2133 ordered_query3286
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0226_2249 :
    rowColumnCheck integerGrams directData pair0226 2249 = true := by
  apply row_decoded_column integerGrams directData pair0226 pair2249
    2249 pair_query2249.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0226 pair2249
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0226 pair2249
      3 31 59 66 0
      0 0 0 0
      pair_query0226.permutations pair_query2249.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0226 pair2249
        226 2249 168 2 9 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0226 pair_query2249
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 59 66 31
        24 2 9 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0260 ordered_query4453
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 66 59 31
        176 3 0 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0267 ordered_query3984
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 59 66 3
        176 3 4 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2136 ordered_query4425
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 66 59 3
        24 2 7 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2143 ordered_query3956
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0227_0031 :
    rowColumnCheck integerGrams directData pair0227 31 = true := by
  apply row_decoded_column integerGrams directData pair0227 pair0031
    31 pair_query0031.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0227 pair0031
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0227 pair0031
      3 32 0 31 0
      0 0 0 0
      pair_query0227.permutations pair_query0031.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0227 pair0031
        227 31 40 2 9 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0227 pair_query0031
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 0 31 32
        128 1 10 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0201 ordered_query2109
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 31 0 32
        168 2 9 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0232 ordered_query0032
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 0 31 3
        168 2 17 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2144 ordered_query2080
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 31 0 3
        128 1 26 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2175 ordered_query0003
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1040 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0227_0096 :
    rowColumnCheck integerGrams directData pair0227 96 = true := by
  apply row_decoded_column integerGrams directData pair0227 pair0096
    96 pair_query0096.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0227 pair0096
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0227 pair0096
      3 32 1 30 0
      0 0 0 0
      pair_query0227.permutations pair_query0096.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0227 pair0096
        227 96 40 2 9 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0227 pair_query0096
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 1 30 32
        136 1 30 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0202 ordered_query2042
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 30 1 32
        160 2 1 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0231 ordered_query0099
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 1 30 3
        160 2 18 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2145 ordered_query2013
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 30 1 3
        136 1 16 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2174 ordered_query0070
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0660 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0227_0164 :
    rowColumnCheck integerGrams directData pair0227 164 = true := by
  apply row_decoded_column integerGrams directData pair0227 pair0164
    164 pair_query0164.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0227 pair0164
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0227 pair0164
      3 32 2 33 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0227.permutations pair_query0164.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0227 pair0164
        227 164 40 2 9 8 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0227 pair_query0164
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 2 33 32
        8 1 30 36 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0203 ordered_query2243
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 33 2 32
        32 1 3 2 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0234 ordered_query0166
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 2 33 3
        32 1 12 13 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query2146 ordered_query2214
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0493 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 33 2 3
        8 1 26 20 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2177 ordered_query0137
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1060 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0227_0227 :
    rowColumnCheck integerGrams directData pair0227 227 = true := by
  apply row_decoded_column integerGrams directData pair0227 pair0227
    227 pair_query0227.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0227 pair0227
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0227 pair0227
      3 32 3 32 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0227.permutations pair_query0227.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0227 pair0227
        227 227 40 2 9 9 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0227 pair_query0227
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 32 32
        0 0 3 32 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query2176
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 32 3 32
        40 2 9 9 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0233 ordered_query0233
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 3 32 3
        40 2 18 18 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query2147 ordered_query2147
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0522 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 32 3 3
        0 0 32 3 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2176 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2147 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0227_0354 :
    rowColumnCheck integerGrams directData pair0227 354 = true := by
  apply row_decoded_column integerGrams directData pair0227 pair0354
    354 pair_query0354.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0227 pair0354
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0227 pair0354
      3 32 5 34 0
      0 0 0 0
      pair_query0227.permutations pair_query0354.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0227 pair0354
        227 354 40 2 9 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0227 pair_query0354
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 5 34 32
        140 2 9 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0206 ordered_query2310
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 34 5 32
        164 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0235 ordered_query0367
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 5 34 3
        164 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2149 ordered_query2281
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 34 5 3
        140 2 4 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2178 ordered_query0338
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0130 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0227_0593 :
    rowColumnCheck integerGrams directData pair0227 593 = true := by
  apply row_decoded_column integerGrams directData pair0227 pair0593
    593 pair_query0593.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0227 pair0593
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0227 pair0593
      3 32 9 35 0
      0 0 0 0
      pair_query0227.permutations pair_query0593.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0227 pair0593
        227 593 40 2 9 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0227 pair_query0593
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 9 35 32
        204 2 9 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0210 ordered_query2377
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 35 9 32
        228 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0236 ordered_query0635
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 9 35 3
        228 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2153 ordered_query2348
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 35 9 3
        204 2 4 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2179 ordered_query0606
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0130 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0227_0816 :
    rowColumnCheck integerGrams directData pair0227 816 = true := by
  apply row_decoded_column integerGrams directData pair0227 pair0816
    816 pair_query0816.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0227 pair0816
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0227 pair0816
      3 32 13 36 0
      0 0 0 0
      pair_query0227.permutations pair_query0816.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0227 pair0816
        227 816 40 2 9 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0227 pair_query0816
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 13 36 32
        200 2 9 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0214 ordered_query2444
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 36 13 32
        224 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0237 ordered_query0903
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 13 36 3
        224 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2157 ordered_query2415
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 36 13 3
        200 2 4 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2180 ordered_query0874
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0130 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0227_0960 :
    rowColumnCheck integerGrams directData pair0227 960 = true := by
  apply row_decoded_column integerGrams directData pair0227 pair0960
    960 pair_query0960.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0227 pair0960
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0227 pair0960
      3 32 16 24 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0227.permutations pair_query0960.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0227 pair0960
        227 960 40 2 9 11 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0227 pair_query0960
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 16 24 32
        130 2 1 23 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0217 ordered_query1640
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 24 16 32
        170 2 9 20 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0225 ordered_query1104
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 16 24 3
        170 2 25 18 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query2160 ordered_query1611
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0718 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 24 16 3
        130 2 26 10 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2168 ordered_query1075
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0738 (by decide +kernel))
  · exact scalar047_00

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
