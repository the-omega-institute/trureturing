/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch006
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch006.coefficient_0512_2159
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0512_2159 :
    rowColumnCheck integerGrams directData pair0512 2159 = true := by
  apply row_decoded_column integerGrams directData pair0512 pair2159
    2159 pair_query2159.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair2159
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0512 pair2159
      8 12 52 53 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0512.permutations pair_query2159.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0512 pair2159
        512 2159 4 1 10 18 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0512 pair_query2159
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 52 53 12
        17 1 5 16 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0588 ordered_query3563
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 53 52 12
        21 2 8 18 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0589 ordered_query3496
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 52 53 8
        21 2 9 19 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0856 ordered_query3559
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 53 52 8
        17 1 6 15 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0857 ordered_query3492
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0255 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0512_2227 :
    rowColumnCheck integerGrams directData pair0512 2227 = true := by
  apply row_decoded_column integerGrams directData pair0512 pair2227
    2227 pair_query2227.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair2227
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0512 pair2227
      8 12 57 61 0
      0 0 0 0
      pair_query0512.permutations pair_query2227.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0512 pair2227
        512 2227 4 1 10 9 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0512 pair_query2227
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 57 61 12
        84 2 1 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0593 ordered_query4099
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 61 57 12
        80 2 8 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0597 ordered_query3831
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 57 61 8
        80 2 1 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0861 ordered_query4095
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 61 57 8
        84 2 9 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0865 ordered_query3827
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0262 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0512_2264 :
    rowColumnCheck integerGrams directData pair0512 2264 = true := by
  apply row_decoded_column integerGrams directData pair0512 pair2264
    2264 pair_query2264.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair2264
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0512 pair2264
      8 12 62 63 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0512.permutations pair_query2264.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0512 pair2264
        512 2264 4 1 10 19 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0512 pair_query2264
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 62 63 12
        16 1 5 16 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0598 ordered_query4233
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 63 62 12
        20 2 8 18 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0599 ordered_query4166
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 62 63 8
        20 2 9 19 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0866 ordered_query4229
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 63 62 8
        16 1 6 15 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0867 ordered_query4162
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0255 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0513_0005 :
    rowColumnCheck integerGrams directData pair0513 5 = true := by
  apply row_decoded_column integerGrams directData pair0513 pair0005
    5 pair_query0005.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair0005
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0513 pair0005
      8 13 0 5 0
      0 0 0 0
      pair_query0513.permutations pair_query0005.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0513 pair0005
        513 5 12 2 10 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0513 pair_query0005
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 5 13
        68 1 10 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0536 ordered_query0348
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0421 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 5 0 13
        72 2 20 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0541 ordered_query0013
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 0 5 8
        72 2 17 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0871 ordered_query0343
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 5 0 8
        68 1 31 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0876 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1240 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0513_0070 :
    rowColumnCheck integerGrams directData pair0513 70 = true := by
  apply row_decoded_column integerGrams directData pair0513 pair0070
    70 pair_query0070.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair0070
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0513 pair0070
      8 13 1 4 0
      0 0 0 0
      pair_query0513.permutations pair_query0070.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0513 pair0070
        513 70 12 2 10 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0513 pair_query0070
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 1 4 13
        76 2 10 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0537 ordered_query0281
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 1 13
        64 1 20 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0540 ordered_query0080
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0801 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 1 4 8
        64 1 11 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0872 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0470 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 4 1 8
        76 2 25 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0875 ordered_query0075
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0513_0138 :
    rowColumnCheck integerGrams directData pair0513 138 = true := by
  apply row_decoded_column integerGrams directData pair0513 pair0138
    138 pair_query0138.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair0138
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0513 pair0138
      8 13 2 7 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0513.permutations pair_query0138.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0513 pair0138
        513 138 12 2 10 8 14
        1 1 (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0513 pair_query0138
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 2 7 13
        204 2 10 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0538 ordered_query0482
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 7 2 13
        192 2 20 8 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0543 ordered_query0147
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 2 7 8
        192 2 19 25 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query0873 ordered_query0477
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 7 2 8
        204 2 26 1 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0878 ordered_query0142
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0513_0201 :
    rowColumnCheck integerGrams directData pair0513 201 = true := by
  apply row_decoded_column integerGrams directData pair0513 pair0201
    201 pair_query0201.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair0201
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0513 pair0201
      8 13 3 6 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0513.permutations pair_query0201.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0513 pair0201
        513 201 12 2 10 9 14
        1 1 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0513 pair_query0201
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 3 6 13
        196 2 10 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0539 ordered_query0415
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 6 3 13
        200 2 20 9 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0542 ordered_query0214
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 3 6 8
        200 2 18 25 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query0874 ordered_query0410
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 6 3 8
        196 2 27 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0877 ordered_query0209
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_0513_0513 :
    rowColumnCheck integerGrams directData pair0513 513 = true := by
  apply row_decoded_column integerGrams directData pair0513 pair0513
    513 pair_query0513.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair0513
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0513 pair0513
      8 13 8 13 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0513.permutations pair_query0513.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0513 pair0513
        513 513 12 2 10 10 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0513 pair_query0513
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 13 13
        0 0 8 13 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query0884
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0549 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 13 8 13
        12 2 20 20 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0549 ordered_query0549
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 8 13 8
        12 2 25 25 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query0879 ordered_query0879
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 13 8 8
        0 0 13 8 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0884 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0879 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0513_0570 :
    rowColumnCheck integerGrams directData pair0513 570 = true := by
  apply row_decoded_column integerGrams directData pair0513 pair0570
    570 pair_query0570.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair0570
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0513 pair0570
      8 13 9 12 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query0513.permutations pair_query0570.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0513 pair0570
        513 570 12 2 10 11 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0513 pair_query0570
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 12 13
        8 1 2 3 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query0817
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 9 13
        4 1 20 21 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0548 ordered_query0616
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0821 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 9 12 8
        4 1 31 30 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0880 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 12 9 8
        8 1 13 12 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query0883 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0532 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_0513_0630 :
    rowColumnCheck integerGrams directData pair0513 630 = true := by
  apply row_decoded_column integerGrams directData pair0513 pair0630
    630 pair_query0630.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair0630
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0513 pair0630
      8 13 10 15 0
      0 0 0 0
      pair_query0513.permutations pair_query0630.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0513 pair0630
        513 630 12 2 10 12 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0513 pair_query0630
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 15 13
        136 1 2 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query1018
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 15 10 13
        132 2 20 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0551 ordered_query0683
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 10 15 8
        132 2 27 25 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0881 ordered_query1013
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0781 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 15 10 8
        136 1 23 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0886 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0932 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0513_0685 :
    rowColumnCheck integerGrams directData pair0513 685 = true := by
  apply row_decoded_column integerGrams directData pair0513 pair0685
    685 pair_query0685.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair0685
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0513 pair0685
      8 13 11 14 0
      0 0 0 0
      pair_query0513.permutations pair_query0685.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0513 pair0685
        513 685 12 2 10 13 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0513 pair_query0685
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 14 13
        128 1 2 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query0951
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 14 11 13
        140 2 20 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0550 ordered_query0750
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 11 14 8
        140 2 26 25 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0882 ordered_query0946
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 14 11 8
        128 1 33 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0885 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1332 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0513_1006 :
    rowColumnCheck integerGrams directData pair0513 1006 = true := by
  apply row_decoded_column integerGrams directData pair0513 pair1006
    1006 pair_query1006.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair1006
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0513 pair1006
      8 13 17 20 0
      0 0 0 0
      pair_query0513.permutations pair_query1006.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0513 pair1006
        513 1006 12 2 10 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0513 pair_query1006
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 17 20 13
        78 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0553 ordered_query1353
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 20 17 13
        66 2 8 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0556 ordered_query1152
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 17 20 8
        66 2 2 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0888 ordered_query1348
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 20 17 8
        78 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0891 ordered_query1147
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0513_1335 :
    rowColumnCheck integerGrams directData pair0513 1335 = true := by
  apply row_decoded_column integerGrams directData pair0513 pair1335
    1335 pair_query1335.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair1335
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0513 pair1335
      8 13 24 27 0
      0 0 0 0
      pair_query0513.permutations pair_query1335.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0513 pair1335
        513 1335 12 2 10 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0513 pair_query1335
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 24 27 13
        110 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0560 ordered_query1822
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 27 24 13
        98 2 8 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0563 ordered_query1621
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 24 27 8
        98 2 2 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0895 ordered_query1817
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 27 24 8
        110 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0898 ordered_query1616
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0513_1615 :
    rowColumnCheck integerGrams directData pair0513 1615 = true := by
  apply row_decoded_column integerGrams directData pair0513 pair1615
    1615 pair_query1615.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair1615
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0513 pair1615
      8 13 31 34 0
      0 0 0 0
      pair_query0513.permutations pair_query1615.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0513 pair1615
        513 1615 12 2 10 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0513 pair_query1615
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 31 34 13
        108 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0567 ordered_query2291
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 34 31 13
        96 2 8 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0570 ordered_query2090
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 31 34 8
        96 2 2 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0902 ordered_query2286
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 34 31 8
        108 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0905 ordered_query2085
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0513_1846 :
    rowColumnCheck integerGrams directData pair0513 1846 = true := by
  apply row_decoded_column integerGrams directData pair0513 pair1846
    1846 pair_query1846.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair1846
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0513 pair1846
      8 13 38 41 0
      0 0 0 0
      pair_query0513.permutations pair_query1846.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0513 pair1846
        513 1846 12 2 10 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0513 pair_query1846
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 38 41 13
        77 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0574 ordered_query2760
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 41 38 13
        65 2 8 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0577 ordered_query2559
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 38 41 8
        65 2 2 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0909 ordered_query2755
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 41 38 8
        77 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0912 ordered_query2554
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0513_2091 :
    rowColumnCheck integerGrams directData pair0513 2091 = true := by
  apply row_decoded_column integerGrams directData pair0513 pair2091
    2091 pair_query2091.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair2091
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0513 pair2091
      8 13 48 51 0
      0 0 0 0
      pair_query0513.permutations pair_query2091.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0513 pair2091
        513 2091 12 2 10 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0513 pair_query2091
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 48 51 13
        93 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0584 ordered_query3430
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 51 48 13
        81 2 8 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0587 ordered_query3229
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 48 51 8
        81 2 2 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0919 ordered_query3425
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 51 48 8
        93 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0922 ordered_query3224
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0513_2236 :
    rowColumnCheck integerGrams directData pair0513 2236 = true := by
  apply row_decoded_column integerGrams directData pair0513 pair2236
    2236 pair_query2236.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair2236
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0513 pair2236
      8 13 58 61 0
      0 0 0 0
      pair_query0513.permutations pair_query2236.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0513 pair2236
        513 2236 12 2 10 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0513 pair_query2236
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 58 61 13
        92 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0594 ordered_query4100
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 61 58 13
        80 2 8 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0597 ordered_query3899
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 58 61 8
        80 2 2 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0929 ordered_query4095
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 61 58 8
        92 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0932 ordered_query3894
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0514_0006 :
    rowColumnCheck integerGrams directData pair0514 6 = true := by
  apply row_decoded_column integerGrams directData pair0514 pair0006
    6 pair_query0006.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair0006
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0514 pair0006
      8 14 0 6 0
      0 0 0 0
      pair_query0514.permutations pair_query0006.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0514 pair0006
        514 6 140 2 10 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0514 pair_query0006
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 6 14
        68 1 10 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0536 ordered_query0416
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0422 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 6 0 14
        200 2 20 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0542 ordered_query0014
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 0 6 8
        200 2 17 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0938 ordered_query0410
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 6 0 8
        68 1 32 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0944 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1280 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0514_0073 :
    rowColumnCheck integerGrams directData pair0514 73 = true := by
  apply row_decoded_column integerGrams directData pair0514 pair0073
    73 pair_query0073.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair0073
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0514 pair0073
      8 14 1 7 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0514.permutations pair_query0073.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0514 pair0073
        514 73 140 2 10 8 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0514 pair_query0073
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 1 7 14
        76 2 10 23 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0537 ordered_query0483
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 7 1 14
        192 2 20 9 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0543 ordered_query0081
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 1 7 8
        192 2 18 25 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query0939 ordered_query0477
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 7 1 8
        76 2 26 1 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0945 ordered_query0075
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_0514_0135 :
    rowColumnCheck integerGrams directData pair0514 135 = true := by
  apply row_decoded_column integerGrams directData pair0514 pair0135
    135 pair_query0135.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair0135
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0514 pair0135
      8 14 2 4 0
      0 0 0 0
      pair_query0514.permutations pair_query0135.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0514 pair0135
        514 135 140 2 10 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0514 pair_query0135
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 2 4 14
        204 2 10 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0538 ordered_query0282
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 2 14
        64 1 20 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0540 ordered_query0148
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0802 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 2 4 8
        64 1 12 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0940 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0510 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 4 2 8
        204 2 25 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0942 ordered_query0142
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
