/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First037/ColumnBatches/Batch012
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First037/ColumnBatches/Batch012.coefficient_1823_2035
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.MapsAndSupport040
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1823_2035 :
    rowColumnCheck integerGrams directData pair1823 2035 = true := by
  apply row_decoded_column integerGrams directData pair1823 pair2035
    2035 pair_query2035.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1823 pair2035
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1823 pair2035
      37 47 45 55 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1823.permutations pair_query2035.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1823 pair2035
        1823 2035 16 1 10 18 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1823 pair_query2035
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 45 55 47
        34 1 7 18 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query2524 ordered_query3732
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 55 45 47
        50 2 24 25 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query2534 ordered_query3062
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 45 55 37
        50 2 20 21 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3194 ordered_query3722
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 55 45 37
        34 1 8 17 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3204 ordered_query3052
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0337 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_1823_2057 :
    rowColumnCheck integerGrams directData pair1823 2057 = true := by
  apply row_decoded_column integerGrams directData pair1823 pair2057
    2057 pair_query2057.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1823 pair2057
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1823 pair2057
      37 47 46 56 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1823.permutations pair_query2057.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1823 pair2057
        1823 2057 16 1 10 19 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1823 pair_query2057
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 46 56 47
        32 1 7 18 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query2525 ordered_query3799
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 56 46 47
        48 2 24 25 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query2535 ordered_query3129
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 46 56 37
        48 2 20 21 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3195 ordered_query3789
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 56 46 37
        32 1 8 17 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3205 ordered_query3119
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0337 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_1824_0058 :
    rowColumnCheck integerGrams directData pair1824 58 = true := by
  apply row_decoded_column integerGrams directData pair1824 pair0058
    58 pair_query0058.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1824 pair0058
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1824 pair0058
      37 48 0 58 0
      0 0 0 0
      pair_query1824.permutations pair_query0058.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1824 pair0058
        1824 58 24 2 11 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1824 pair_query0058
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 0 58 48
        1 1 10 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2479 ordered_query3934
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0431 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 58 0 48
        25 2 20 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2537 ordered_query0048
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 0 58 37
        25 2 17 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3216 ordered_query3923
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 58 0 37
        1 1 21 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3274 ordered_query0037
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0840 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1824_0123 :
    rowColumnCheck integerGrams directData pair1824 123 = true := by
  apply row_decoded_column integerGrams directData pair1824 pair0123
    123 pair_query0123.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1824 pair0123
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1824 pair0123
      37 48 1 57 0
      0 0 0 0
      pair_query1824.permutations pair_query0123.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1824 pair0123
        1824 123 24 2 11 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1824 pair_query0123
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 1 57 48
        9 2 10 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2480 ordered_query3867
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 57 1 48
        17 1 20 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2536 ordered_query0115
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0801 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 1 57 37
        17 1 11 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3217 ordered_query3856
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0470 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 57 1 37
        9 2 21 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3273 ordered_query0104
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0589 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1824_0191 :
    rowColumnCheck integerGrams directData pair1824 191 = true := by
  apply row_decoded_column integerGrams directData pair1824 pair0191
    191 pair_query0191.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1824 pair0191
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1824 pair0191
      37 48 2 60 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query1824.permutations pair_query0191.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1824 pair0191
        1824 191 24 2 11 8 14
        (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1824 pair_query0191
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 2 60 48
        137 2 10 27 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2481 ordered_query4068
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 60 2 48
        145 2 20 8 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query2539 ordered_query0182
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 2 60 37
        145 2 19 25 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3218 ordered_query4057
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 60 2 37
        137 2 22 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3276 ordered_query0171
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_1824_0254 :
    rowColumnCheck integerGrams directData pair1824 254 = true := by
  apply row_decoded_column integerGrams directData pair1824 pair0254
    254 pair_query0254.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1824 pair0254
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1824 pair0254
      37 48 3 59 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query1824.permutations pair_query0254.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1824 pair0254
        1824 254 24 2 11 9 14
        (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1824 pair_query0254
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 3 59 48
        129 2 10 26 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2482 ordered_query4001
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 59 3 48
        153 2 20 9 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query2538 ordered_query0249
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 3 59 37
        153 2 18 25 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3219 ordered_query3990
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 59 3 37
        129 2 23 1 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3275 ordered_query0238
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0645 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_1824_0381 :
    rowColumnCheck integerGrams directData pair1824 381 = true := by
  apply row_decoded_column integerGrams directData pair1824 pair0381
    381 pair_query0381.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1824 pair0381
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1824 pair0381
      37 48 5 61 0
      0 0 0 0
      pair_query1824.permutations pair_query0381.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1824 pair0381
        1824 381 24 2 11 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1824 pair_query0381
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 5 61 48
        13 3 7 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2484 ordered_query4135
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 61 5 48
        21 2 20 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2540 ordered_query0383
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 5 61 37
        21 2 11 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3221 ordered_query4124
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 61 5 37
        13 3 14 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3277 ordered_query0372
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1824_0620 :
    rowColumnCheck integerGrams directData pair1824 620 = true := by
  apply row_decoded_column integerGrams directData pair1824 pair0620
    620 pair_query0620.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1824 pair0620
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1824 pair0620
      37 48 9 62 0
      0 0 0 0
      pair_query1824.permutations pair_query0620.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1824 pair0620
        1824 620 24 2 11 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1824 pair_query0620
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 9 62 48
        77 3 7 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2488 ordered_query4202
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 62 9 48
        85 2 20 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2541 ordered_query0651
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 9 62 37
        85 2 11 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3225 ordered_query4191
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 62 9 37
        77 3 14 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3278 ordered_query0640
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1824_0843 :
    rowColumnCheck integerGrams directData pair1824 843 = true := by
  apply row_decoded_column integerGrams directData pair1824 pair0843
    843 pair_query0843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1824 pair0843
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1824 pair0843
      37 48 13 63 0
      0 0 0 0
      pair_query1824.permutations pair_query0843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1824 pair0843
        1824 843 24 2 11 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1824 pair_query0843
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 13 63 48
        73 3 7 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2492 ordered_query4269
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 63 13 48
        81 2 20 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2542 ordered_query0919
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 13 63 37
        81 2 11 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3229 ordered_query4258
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 63 13 37
        73 3 14 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3279 ordered_query0908
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1824_1050 :
    rowColumnCheck integerGrams directData pair1824 1050 = true := by
  apply row_decoded_column integerGrams directData pair1824 pair1050
    1050 pair_query1050.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1824 pair1050
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1824 pair1050
      37 48 17 64 0
      0 0 0 0
      pair_query1824.permutations pair_query1050.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1824 pair1050
        1824 1050 24 2 11 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1824 pair_query1050
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 17 64 48
        11 3 7 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2496 ordered_query4336
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 64 17 48
        19 2 20 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2543 ordered_query1187
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 17 64 37
        19 2 11 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3233 ordered_query4325
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 64 17 37
        11 3 14 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3280 ordered_query1176
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1824_1373 :
    rowColumnCheck integerGrams directData pair1824 1373 = true := by
  apply row_decoded_column integerGrams directData pair1824 pair1373
    1373 pair_query1373.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1824 pair1373
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1824 pair1373
      37 48 24 65 0
      0 0 0 0
      pair_query1824.permutations pair_query1373.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1824 pair1373
        1824 1373 24 2 11 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1824 pair_query1373
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 24 65 48
        43 3 7 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2503 ordered_query4403
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 65 24 48
        51 2 20 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2544 ordered_query1656
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 24 65 37
        51 2 11 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3240 ordered_query4392
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 65 24 37
        43 3 14 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3281 ordered_query1645
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1824_1647 :
    rowColumnCheck integerGrams directData pair1824 1647 = true := by
  apply row_decoded_column integerGrams directData pair1824 pair1647
    1647 pair_query1647.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1824 pair1647
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1824 pair1647
      37 48 31 66 0
      0 0 0 0
      pair_query1824.permutations pair_query1647.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1824 pair1647
        1824 1647 24 2 11 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1824 pair_query1647
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 31 66 48
        41 3 7 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2510 ordered_query4470
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 66 31 48
        49 2 20 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2545 ordered_query2125
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 31 66 37
        49 2 11 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3247 ordered_query4459
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 66 31 37
        41 3 14 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3282 ordered_query2114
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1824_1824 :
    rowColumnCheck integerGrams directData pair1824 1824 = true := by
  apply row_decoded_column integerGrams directData pair1824 pair1824
    1824 pair_query1824.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1824 pair1824
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1824 pair1824
      37 48 37 48 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query1824.permutations pair_query1824.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1824 pair1824
        1824 1824 24 2 11 11 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1824 pair_query1824
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 48 48
        0 0 37 48 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2516 ordered_query3264
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 48 37 48
        24 2 24 24 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query2527 ordered_query2527
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0696 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 37 48 37
        24 2 21 21 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3253 ordered_query3253
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 48 37 37
        0 0 48 37 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3264 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3253 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_1824_1852 :
    rowColumnCheck integerGrams directData pair1824 1852 = true := by
  apply row_decoded_column integerGrams directData pair1824 pair1852
    1852 pair_query1852.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1824 pair1852
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1824 pair1852
      37 48 38 47 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query1824.permutations pair_query1852.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1824 pair1852
        1824 1852 24 2 11 10 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1824 pair_query1852
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 38 47 48
        8 1 7 8 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query2517 ordered_query3197
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 47 38 48
        16 1 30 31 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2526 ordered_query2594
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 38 47 37
        16 1 21 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3254 ordered_query3186
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0860 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 47 38 37
        8 1 18 17 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3263 ordered_query2583
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0737 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_1824_1883 :
    rowColumnCheck integerGrams directData pair1824 1883 = true := by
  apply row_decoded_column integerGrams directData pair1824 pair1883
    1883 pair_query1883.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1824 pair1883
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1824 pair1883
      37 48 39 50 0
      0 0 0 0
      pair_query1824.permutations pair_query1883.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1824 pair1883
        1824 1883 24 2 11 13 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1824 pair_query1883
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 39 50 48
        136 1 7 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2518 ordered_query3398
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 50 39 48
        144 2 24 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2529 ordered_query2661
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 39 50 37
        144 2 23 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3255 ordered_query3387
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 50 39 37
        136 1 28 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3266 ordered_query2650
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1137 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1824_1909 :
    rowColumnCheck integerGrams directData pair1824 1909 = true := by
  apply row_decoded_column integerGrams directData pair1824 pair1909
    1909 pair_query1909.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1824 pair1909
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1824 pair1909
      37 48 40 49 0
      0 0 0 0
      pair_query1824.permutations pair_query1909.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1824 pair1909
        1824 1909 24 2 11 12 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1824 pair_query1909
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 40 49 48
        128 1 7 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2519 ordered_query3331
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 49 40 48
        152 2 24 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2528 ordered_query2728
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 40 49 37
        152 2 22 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3256 ordered_query3320
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 49 40 37
        128 1 38 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3265 ordered_query2717
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1537 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1825_0059 :
    rowColumnCheck integerGrams directData pair1825 59 = true := by
  apply row_decoded_column integerGrams directData pair1825 pair0059
    59 pair_query0059.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1825 pair0059
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1825 pair0059
      37 49 0 59 0
      0 0 0 0
      pair_query1825.permutations pair_query0059.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1825 pair0059
        1825 59 152 2 11 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1825 pair_query0059
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 0 59 49
        1 1 10 32 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2479 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0432 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 59 0 49
        153 2 20 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2538 ordered_query0049
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 0 59 37
        153 2 17 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3283 ordered_query3990
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 0 37
        1 1 22 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3342 ordered_query0037
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0880 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1825_0126 :
    rowColumnCheck integerGrams directData pair1825 126 = true := by
  apply row_decoded_column integerGrams directData pair1825 pair0126
    126 pair_query0126.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1825 pair0126
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1825 pair0126
      37 49 1 60 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query1825.permutations pair_query0126.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1825 pair0126
        1825 126 152 2 11 8 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1825 pair_query0126
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 1 60 49
        9 2 10 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2480 ordered_query4069
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 60 1 49
        145 2 20 9 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query2539 ordered_query0116
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 1 60 37
        145 2 18 25 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3284 ordered_query4057
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 60 1 37
        9 2 22 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3343 ordered_query0104
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_1825_0188 :
    rowColumnCheck integerGrams directData pair1825 188 = true := by
  apply row_decoded_column integerGrams directData pair1825 pair0188
    188 pair_query0188.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1825 pair0188
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1825 pair0188
      37 49 2 57 0
      0 0 0 0
      pair_query1825.permutations pair_query0188.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1825 pair0188
        1825 188 152 2 11 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1825 pair_query0188
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 2 57 49
        137 2 10 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2481 ordered_query3868
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 57 2 49
        17 1 20 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2536 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0802 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 57 37
        17 1 12 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3285 ordered_query3856
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0510 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 57 2 37
        137 2 21 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3340 ordered_query0171
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0589 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
