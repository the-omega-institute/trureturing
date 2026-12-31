/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/Columns22
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_2078_2197 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/Columns22.coefficient_2078_2197
   digest: Exact coefficient_2078_2197 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.MapsAndSupport050
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2078_2197 :
    rowColumnCheck integerGrams directData pair2078 2197 = true := by
  apply row_decoded_column integerGrams directData pair2078 pair2197
    2197 pair_query2197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair2197
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2078 pair2197
      47 57 54 64 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2078.permutations pair_query2197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2078 pair2197
        2078 2197 1 1 10 17 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2078 pair_query2197
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 54 64 57
        2 1 8 19 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3203 ordered_query4345
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0339 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 64 54 57
        3 2 20 21 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3213 ordered_query3675
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 54 64 47
        3 2 24 25 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3873 ordered_query4335
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 64 54 47
        2 1 9 18 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3883 ordered_query3665
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0378 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_2078_2210 :
    rowColumnCheck integerGrams directData pair2078 2210 = true := by
  apply row_decoded_column integerGrams directData pair2078 pair2210
    2210 pair_query2210.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair2210
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2078 pair2210
      47 57 55 65 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2078.permutations pair_query2210.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2078 pair2210
        2078 2210 1 1 10 18 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2078 pair_query2210
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 55 65 57
        34 1 8 19 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3204 ordered_query4412
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0339 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 65 55 57
        35 2 20 21 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3214 ordered_query3742
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 55 65 47
        35 2 24 25 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3874 ordered_query4402
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 65 55 47
        34 1 9 18 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3884 ordered_query3732
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0378 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_2078_2222 :
    rowColumnCheck integerGrams directData pair2078 2222 = true := by
  apply row_decoded_column integerGrams directData pair2078 pair2222
    2222 pair_query2222.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair2222
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2078 pair2222
      47 57 56 66 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2078.permutations pair_query2222.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2078 pair2222
        2078 2222 1 1 10 19 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2078 pair_query2222
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 56 66 57
        32 1 8 19 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3205 ordered_query4479
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0339 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 66 56 57
        33 2 20 21 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3215 ordered_query3809
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 56 66 47
        33 2 24 25 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3875 ordered_query4469
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 66 56 47
        32 1 9 18 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3885 ordered_query3799
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0378 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_2079_0038 :
    rowColumnCheck integerGrams directData pair2079 38 = true := by
  apply row_decoded_column integerGrams directData pair2079 pair0038
    38 pair_query0038.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2079 pair0038
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2079 pair0038
      47 58 0 38 0
      0 0 0 0
      pair_query2079.permutations pair_query0038.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2079 pair0038
        2079 38 9 2 10 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2079 pair_query0038
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 0 38 58
        17 1 10 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3149 ordered_query2604
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0421 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 38 0 58
        24 2 20 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3187 ordered_query0058
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 0 38 47
        24 2 17 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3886 ordered_query2593
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 38 0 47
        17 1 31 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3924 ordered_query0047
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1240 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2079_0103 :
    rowColumnCheck integerGrams directData pair2079 103 = true := by
  apply row_decoded_column integerGrams directData pair2079 pair0103
    103 pair_query0103.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2079 pair0103
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2079 pair0103
      47 58 1 37 0
      0 0 0 0
      pair_query2079.permutations pair_query0103.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2079 pair0103
        2079 103 9 2 10 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2079 pair_query0103
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 1 37 58
        25 2 10 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3150 ordered_query2537
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 37 1 58
        16 1 20 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3186 ordered_query0125
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0801 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 1 37 47
        16 1 11 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3887 ordered_query2526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0470 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 37 1 47
        25 2 25 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3923 ordered_query0114
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2079_0171 :
    rowColumnCheck integerGrams directData pair2079 171 = true := by
  apply row_decoded_column integerGrams directData pair2079 pair0171
    171 pair_query0171.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2079 pair0171
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2079 pair0171
      47 58 2 40 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query2079.permutations pair_query0171.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2079 pair0171
        2079 171 9 2 10 8 14
        1 1 (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query2079 pair_query0171
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 2 40 58
        153 2 10 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3151 ordered_query2738
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 40 2 58
        144 2 20 8 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query3189 ordered_query0192
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 2 40 47
        144 2 19 25 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3888 ordered_query2727
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 40 2 47
        153 2 26 1 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3926 ordered_query0181
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_2079_0234 :
    rowColumnCheck integerGrams directData pair2079 234 = true := by
  apply row_decoded_column integerGrams directData pair2079 pair0234
    234 pair_query0234.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2079 pair0234
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2079 pair0234
      47 58 3 39 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query2079.permutations pair_query0234.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2079 pair0234
        2079 234 9 2 10 9 14
        1 1 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query2079 pair_query0234
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 3 39 58
        145 2 10 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3152 ordered_query2671
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 39 3 58
        152 2 20 9 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query3188 ordered_query0259
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 3 39 47
        152 2 18 25 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3889 ordered_query2660
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 39 3 47
        145 2 27 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3925 ordered_query0248
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_2079_0361 :
    rowColumnCheck integerGrams directData pair2079 361 = true := by
  apply row_decoded_column integerGrams directData pair2079 pair0361
    361 pair_query0361.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2079 pair0361
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2079 pair0361
      47 58 5 41 0
      0 0 0 0
      pair_query2079.permutations pair_query0361.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2079 pair0361
        2079 361 9 2 10 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2079 pair_query0361
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 5 41 58
        29 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3154 ordered_query2805
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 41 5 58
        20 2 20 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3190 ordered_query0393
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 5 41 47
        20 2 11 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3891 ordered_query2794
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 41 5 47
        29 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3927 ordered_query0382
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2079_0600 :
    rowColumnCheck integerGrams directData pair2079 600 = true := by
  apply row_decoded_column integerGrams directData pair2079 pair0600
    600 pair_query0600.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2079 pair0600
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2079 pair0600
      47 58 9 42 0
      0 0 0 0
      pair_query2079.permutations pair_query0600.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2079 pair0600
        2079 600 9 2 10 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2079 pair_query0600
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 9 42 58
        93 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3158 ordered_query2872
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 42 9 58
        84 2 20 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3191 ordered_query0661
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 9 42 47
        84 2 11 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3895 ordered_query2861
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 42 9 47
        93 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3928 ordered_query0650
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2079_0823 :
    rowColumnCheck integerGrams directData pair2079 823 = true := by
  apply row_decoded_column integerGrams directData pair2079 pair0823
    823 pair_query0823.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2079 pair0823
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2079 pair0823
      47 58 13 43 0
      0 0 0 0
      pair_query2079.permutations pair_query0823.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2079 pair0823
        2079 823 9 2 10 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2079 pair_query0823
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 13 43 58
        89 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3162 ordered_query2939
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 43 13 58
        80 2 20 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3192 ordered_query0929
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 13 43 47
        80 2 11 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3899 ordered_query2928
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 43 13 47
        89 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3929 ordered_query0918
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2079_1030 :
    rowColumnCheck integerGrams directData pair2079 1030 = true := by
  apply row_decoded_column integerGrams directData pair2079 pair1030
    1030 pair_query1030.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2079 pair1030
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2079 pair1030
      47 58 17 44 0
      0 0 0 0
      pair_query2079.permutations pair_query1030.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2079 pair1030
        2079 1030 9 2 10 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2079 pair_query1030
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 17 44 58
        27 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3166 ordered_query3006
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 44 17 58
        18 2 20 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3193 ordered_query1197
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 17 44 47
        18 2 11 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3903 ordered_query2995
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 44 17 47
        27 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3930 ordered_query1186
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2079_1353 :
    rowColumnCheck integerGrams directData pair2079 1353 = true := by
  apply row_decoded_column integerGrams directData pair2079 pair1353
    1353 pair_query1353.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2079 pair1353
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2079 pair1353
      47 58 24 45 0
      0 0 0 0
      pair_query2079.permutations pair_query1353.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2079 pair1353
        2079 1353 9 2 10 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2079 pair_query1353
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 24 45 58
        59 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3173 ordered_query3073
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 45 24 58
        50 2 20 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3194 ordered_query1666
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 24 45 47
        50 2 11 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3910 ordered_query3062
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 45 24 47
        59 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3931 ordered_query1655
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
