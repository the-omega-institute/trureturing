/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch023
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch023.coefficient_0227_1009
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Entries011Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Entries026Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0227_1009 :
    rowColumnCheck integerGrams directData pair0227 1009 = true := by
  apply row_decoded_column integerGrams directData pair0227 pair1009
    1009 pair_query1009.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0227 pair1009
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0227 pair1009
      3 32 17 23 (-181455657647865285794310501300)
      34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675
      pair_query0227.permutations pair_query1009.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0227 pair1009
        227 1009 40 2 9 10 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0227 pair_query1009
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 17 23 32
        138 2 9 20 28
        (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0218 ordered_query1573
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 23 17 32
        162 2 1 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0224 ordered_query1171
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 17 23 3
        162 2 26 10 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2161 ordered_query1544
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 23 17 3
        138 2 25 18 28
        1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query2167 ordered_query1142
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0718 (by decide +kernel))
  · exact scalar030_01

theorem coefficient_0227_1061 :
    rowColumnCheck integerGrams directData pair0227 1061 = true := by
  apply row_decoded_column integerGrams directData pair0227 pair1061
    1061 pair_query1061.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0227 pair1061
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0227 pair1061
      3 32 18 26 0
      0 0 0 0
      pair_query0227.permutations pair_query1061.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0227 pair1061
        227 1061 40 2 9 13 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0227 pair_query1061
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 18 26 32
        10 2 9 23 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0219 ordered_query1774
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 26 18 32
        34 1 3 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0227 ordered_query1238
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 18 26 3
        34 1 32 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2162 ordered_query1745
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 26 18 3
        10 2 26 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2170 ordered_query1209
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0746 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0227_1108 :
    rowColumnCheck integerGrams directData pair0227 1108 = true := by
  apply row_decoded_column integerGrams directData pair0227 pair1108
    1108 pair_query1108.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0227 pair1108
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0227 pair1108
      3 32 19 25 0
      0 0 0 0
      pair_query0227.permutations pair_query1108.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0227 pair1108
        227 1108 40 2 9 12 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0227 pair_query1108
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 19 25 32
        2 1 3 22 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0220 ordered_query1707
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 25 19 32
        42 2 9 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0226 ordered_query1305
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 19 25 3
        42 2 26 18 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2163 ordered_query1678
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0746 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 25 19 3
        2 1 32 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2169 ordered_query1276
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1293 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0227_1851 :
    rowColumnCheck integerGrams directData pair0227 1851 = true := by
  apply row_decoded_column integerGrams directData pair0227 pair1851
    1851 pair_query1851.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0227 pair1851
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0227 pair1851
      3 32 38 46 0
      0 0 0 0
      pair_query0227.permutations pair_query1851.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0227 pair1851
        227 1851 40 2 9 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0227 pair_query1851
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 38 46 32
        137 2 9 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0239 ordered_query3114
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 46 38 32
        161 3 0 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0247 ordered_query2578
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 38 46 3
        161 3 3 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2182 ordered_query3085
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 46 38 3
        137 2 7 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2190 ordered_query2549
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0227_2096 :
    rowColumnCheck integerGrams directData pair0227 2096 = true := by
  apply row_decoded_column integerGrams directData pair0227 pair2096
    2096 pair_query2096.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0227 pair2096
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0227 pair2096
      3 32 48 56 0
      0 0 0 0
      pair_query0227.permutations pair_query2096.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0227 pair2096
        227 2096 40 2 9 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0227 pair_query2096
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 48 56 32
        153 2 9 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0249 ordered_query3784
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 56 48 32
        177 3 0 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0257 ordered_query3248
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 48 56 3
        177 3 3 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2192 ordered_query3755
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 56 48 3
        153 2 7 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2200 ordered_query3219
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0227_2241 :
    rowColumnCheck integerGrams directData pair0227 2241 = true := by
  apply row_decoded_column integerGrams directData pair0227 pair2241
    2241 pair_query2241.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0227 pair2241
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0227 pair2241
      3 32 58 66 0
      0 0 0 0
      pair_query0227.permutations pair_query2241.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0227 pair2241
        227 2241 40 2 9 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0227 pair_query2241
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 58 66 32
        152 2 9 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0259 ordered_query4454
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 66 58 32
        176 3 0 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0267 ordered_query3918
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 58 66 3
        176 3 3 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2202 ordered_query4425
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 66 58 3
        152 2 7 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2210 ordered_query3889
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0228_0030 :
    rowColumnCheck integerGrams directData pair0228 30 = true := by
  apply row_decoded_column integerGrams directData pair0228 pair0030
    30 pair_query0030.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair0030
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0228 pair0030
      3 33 0 30 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0228.permutations pair_query0030.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0228 pair0030
        228 30 32 1 3 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0228 pair_query0030
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 0 30 33
        128 1 10 6 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query0201 ordered_query2043
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 30 0 33
        160 2 1 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0231 ordered_query0033
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 0 30 3
        160 2 17 10 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query2211 ordered_query2013
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 30 0 3
        128 1 16 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query2241 ordered_query0003
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0640 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_0228_0097 :
    rowColumnCheck integerGrams directData pair0228 97 = true := by
  apply row_decoded_column integerGrams directData pair0228 pair0097
    97 pair_query0097.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair0097
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0228 pair0097
      3 33 1 31 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0228.permutations pair_query0097.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0228 pair0097
        228 97 32 1 3 1 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0228 pair_query0097
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 1 31 33
        136 1 30 26 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0202 ordered_query2110
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 31 1 33
        168 2 9 8 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0232 ordered_query0100
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 1 31 3
        168 2 19 18 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query2212 ordered_query2080
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 31 1 3
        136 1 36 20 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2242 ordered_query0070
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1460 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0228_0163 :
    rowColumnCheck integerGrams directData pair0228 163 = true := by
  apply row_decoded_column integerGrams directData pair0228 pair0163
    163 pair_query0163.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair0163
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0228 pair0163
      3 33 2 32 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0228.permutations pair_query0163.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0228 pair0163
        228 163 32 1 3 2 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0228 pair_query0163
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 2 32 33
        8 1 30 26 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0203 ordered_query2177
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 32 2 33
        40 2 9 8 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0233 ordered_query0167
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 2 32 3
        40 2 19 18 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query2213 ordered_query2147
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 32 2 3
        8 1 36 20 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2243 ordered_query0137
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1460 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0228_0228 :
    rowColumnCheck integerGrams directData pair0228 228 = true := by
  apply row_decoded_column integerGrams directData pair0228 pair0228
    228 pair_query0228.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair0228
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0228 pair0228
      3 33 3 33 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0228.permutations pair_query0228.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0228 pair0228
        228 228 32 1 3 3 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0228 pair_query0228
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 33 33
        0 0 3 33 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query2244
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 33 3 33
        32 1 3 3 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query0234 ordered_query0234
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 3 33 3
        32 1 13 13 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query2214 ordered_query2214
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0533 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 33 3 3
        0 0 33 3 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query2244 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2214 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_0228_0292 :
    rowColumnCheck integerGrams directData pair0228 292 = true := by
  apply row_decoded_column integerGrams directData pair0228 pair0292
    292 pair_query0292.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair0292
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0228 pair0292
      3 33 4 34 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0228.permutations pair_query0292.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0228 pair0292
        228 292 32 1 3 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0228 pair_query0292
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 4 34 33
        132 2 1 13 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0205 ordered_query2311
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 34 4 33
        164 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0235 ordered_query0301
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 4 34 3
        164 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2215 ordered_query2281
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 34 4 3
        132 2 4 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2245 ordered_query0271
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0122 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0228_0535 :
    rowColumnCheck integerGrams directData pair0228 535 = true := by
  apply row_decoded_column integerGrams directData pair0228 pair0535
    535 pair_query0535.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair0535
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0228 pair0535
      3 33 8 35 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0228.permutations pair_query0535.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0228 pair0535
        228 535 32 1 3 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0228 pair_query0535
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 8 35 33
        196 2 1 13 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0209 ordered_query2378
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 35 8 33
        228 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0236 ordered_query0569
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 8 35 3
        228 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2219 ordered_query2348
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 35 8 3
        196 2 4 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2246 ordered_query0539
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0122 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0228_0762 :
    rowColumnCheck integerGrams directData pair0228 762 = true := by
  apply row_decoded_column integerGrams directData pair0228 pair0762
    762 pair_query0762.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair0762
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0228 pair0762
      3 33 12 36 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0228.permutations pair_query0762.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0228 pair0762
        228 762 32 1 3 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0228 pair_query0762
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 12 36 33
        192 2 1 13 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0213 ordered_query2445
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 36 12 33
        224 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0237 ordered_query0837
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 12 36 3
        224 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2223 ordered_query2415
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 36 12 3
        192 2 4 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2247 ordered_query0807
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0122 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0228_0959 :
    rowColumnCheck integerGrams directData pair0228 959 = true := by
  apply row_decoded_column integerGrams directData pair0228 pair0959
    959 pair_query0959.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair0959
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0228 pair0959
      3 33 16 23 0
      0 0 0 0
      pair_query0228.permutations pair_query0959.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0228 pair0959
        228 959 32 1 3 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0228 pair_query0959
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 16 23 33
        130 2 1 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0217 ordered_query1574
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 23 16 33
        162 2 1 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0224 ordered_query1105
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 16 23 3
        162 2 25 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2227 ordered_query1544
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 23 16 3
        130 2 25 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2234 ordered_query1075
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0228_1010 :
    rowColumnCheck integerGrams directData pair0228 1010 = true := by
  apply row_decoded_column integerGrams directData pair0228 pair1010
    1010 pair_query1010.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair1010
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0228 pair1010
      3 33 17 24 0
      0 0 0 0
      pair_query0228.permutations pair_query1010.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0228 pair1010
        228 1010 32 1 3 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0228 pair_query1010
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 17 24 33
        138 2 9 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0218 ordered_query1641
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 24 17 33
        170 2 9 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0225 ordered_query1172
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 17 24 3
        170 2 27 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2228 ordered_query1611
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0774 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 24 17 3
        138 2 27 18 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2235 ordered_query1142
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0774 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0228_1060 :
    rowColumnCheck integerGrams directData pair0228 1060 = true := by
  apply row_decoded_column integerGrams directData pair0228 pair1060
    1060 pair_query1060.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair1060
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0228 pair1060
      3 33 18 25 0
      0 0 0 0
      pair_query0228.permutations pair_query1060.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0228 pair1060
        228 1060 32 1 3 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0228 pair_query1060
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 18 25 33
        10 2 9 22 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0219 ordered_query1708
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 25 18 33
        42 2 9 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0226 ordered_query1239
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 18 25 3
        42 2 27 18 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2229 ordered_query1678
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0774 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 25 18 3
        10 2 27 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2236 ordered_query1209
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0774 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0228_1109 :
    rowColumnCheck integerGrams directData pair0228 1109 = true := by
  apply row_decoded_column integerGrams directData pair0228 pair1109
    1109 pair_query1109.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair1109
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0228 pair1109
      3 33 19 26 0
      0 0 0 0
      pair_query0228.permutations pair_query1109.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0228 pair1109
        228 1109 32 1 3 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0228 pair_query1109
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 19 26 33
        2 1 3 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0220 ordered_query1775
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 26 19 33
        34 1 3 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0227 ordered_query1306
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 19 26 3
        34 1 33 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2230 ordered_query1745
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 26 19 3
        2 1 33 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2237 ordered_query1276
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1333 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0228_1157 :
    rowColumnCheck integerGrams directData pair0228 1157 = true := by
  apply row_decoded_column integerGrams directData pair0228 pair1157
    1157 pair_query1157.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair1157
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0228 pair1157
      3 33 20 27 0
      0 0 0 0
      pair_query0228.permutations pair_query1157.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0228 pair1157
        228 1157 32 1 3 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0228 pair_query1157
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 20 27 33
        134 3 0 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0221 ordered_query1842
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 27 20 33
        166 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0228 ordered_query1373
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 20 27 3
        166 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2231 ordered_query1812
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 27 20 3
        134 3 16 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2238 ordered_query1343
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0228_1204 :
    rowColumnCheck integerGrams directData pair0228 1204 = true := by
  apply row_decoded_column integerGrams directData pair0228 pair1204
    1204 pair_query1204.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair1204
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0228 pair1204
      3 33 21 28 0
      0 0 0 0
      pair_query0228.permutations pair_query1204.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0228 pair1204
        228 1204 32 1 3 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0228 pair_query1204
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 21 28 33
        198 3 0 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0222 ordered_query1909
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 28 21 33
        230 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0229 ordered_query1440
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 21 28 3
        230 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2232 ordered_query1879
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 28 21 3
        198 3 16 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2239 ordered_query1410
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
