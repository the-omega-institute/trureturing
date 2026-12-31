/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First006/Proofs/ColumnBatches/Batch008
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First006/Proofs/ColumnBatches/Batch008.coefficient_0395_0141
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Entries028Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Entries058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0395_0141 :
    rowColumnCheck integerGrams directData pair0395 141 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair0141
    141 pair_query0141.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair0141
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair0141
      6 14 2 10 0
      0 0 0 0
      pair_query0395.permutations pair_query0141.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair0141
        395 141 68 1 12 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query0141
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 10 14
        4 1 12 22 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0404 ordered_query0684
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0502 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 2 14
        64 1 32 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0412 ordered_query0148
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 2 10 6
        64 1 12 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0940 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0502 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 10 2 6
        4 1 32 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0948 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1282 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0395_0206 :
    rowColumnCheck integerGrams directData pair0395 206 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair0206
    206 pair_query0206.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair0206
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair0206
      6 14 3 11 0
      0 0 0 0
      pair_query0395.permutations pair_query0206.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair0206
        395 206 68 1 12 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query0206
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 3 11 14
        12 2 18 23 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0405 ordered_query0751
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 11 3 14
        72 2 26 9 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0413 ordered_query0215
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 3 11 6
        72 2 18 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0941 ordered_query0743
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 11 3 6
        12 2 26 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0949 ordered_query0207
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0395_0270 :
    rowColumnCheck integerGrams directData pair0395 270 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair0270
    270 pair_query0270.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair0270
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair0270
      6 14 4 12 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0395.permutations pair_query0270.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair0270
        395 270 68 1 12 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query0270
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 12 14
        136 1 11 3 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0406 ordered_query0818
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0443 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 12 4 14
        204 2 21 20 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0414 ordered_query0282
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 4 12 6
        204 2 25 24 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0942 ordered_query0810
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0724 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 12 4 6
        136 1 13 1 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0950 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0521 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0395_0333 :
    rowColumnCheck integerGrams directData pair0395 333 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair0333
    333 pair_query0333.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair0333
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair0333
      6 14 5 13 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query0395.permutations pair_query0333.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair0333
        395 333 68 1 12 11 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query0333
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 13 14
        128 1 21 33 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query0885
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0873 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 13 5 14
        196 2 22 23 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0415 ordered_query0349
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 5 13 6
        196 2 26 27 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0943 ordered_query0877
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 13 5 6
        128 1 23 31 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0951 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0951 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_0395_0395 :
    rowColumnCheck integerGrams directData pair0395 395 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair0395
    395 pair_query0395.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair0395
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair0395
      6 14 6 14 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query0395.permutations pair_query0395.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair0395
        395 395 68 1 12 12 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query0395
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 14 14
        0 0 6 14 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query0952
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0416 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 6 14
        68 1 22 22 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query0416 ordered_query0416
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0902 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 6 14 6
        68 1 32 32 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query0944 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 14 6 6
        0 0 14 6 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query0952 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0944 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_0395_0456 :
    rowColumnCheck integerGrams directData pair0395 456 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair0456
    456 pair_query0456.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair0456
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair0456
      6 14 7 15 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query0395.permutations pair_query0456.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair0456
        395 456 68 1 12 13 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query0456
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 15 14
        8 1 21 33 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0409 ordered_query1019
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0873 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 15 7 14
        76 2 22 23 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0417 ordered_query0483
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 7 15 6
        76 2 26 27 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0945 ordered_query1011
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 15 7 6
        8 1 23 31 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0953 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0951 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_0395_0957 :
    rowColumnCheck integerGrams directData pair0395 957 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair0957
    957 pair_query0957.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair0957
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair0957
      6 14 16 21 0
      0 0 0 0
      pair_query0395.permutations pair_query0957.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair0957
        395 957 68 1 12 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query0957
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 16 21 14
        142 3 2 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0418 ordered_query1421
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 21 16 14
        202 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0423 ordered_query1086
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 16 21 6
        202 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0954 ordered_query1413
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 21 16 6
        142 3 6 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0959 ordered_query1078
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0395_1152 :
    rowColumnCheck integerGrams directData pair0395 1152 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair1152
    1152 pair_query1152.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair1152
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair1152
      6 14 20 22 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0395.permutations pair_query1152.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair1152
        395 1152 68 1 12 14 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query1152
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 20 22 14
        138 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0422 ordered_query1488
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 22 20 14
        206 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0424 ordered_query1354
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 20 22 6
        206 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0958 ordered_query1480
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 22 20 6
        138 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0960 ordered_query1346
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0395_1293 :
    rowColumnCheck integerGrams directData pair0395 1293 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair1293
    1293 pair_query1293.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair1293
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair1293
      6 14 23 28 0
      0 0 0 0
      pair_query0395.permutations pair_query1293.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair1293
        395 1293 68 1 12 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query1293
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 23 28 14
        174 3 2 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0425 ordered_query1890
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 28 23 14
        234 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0430 ordered_query1555
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 23 28 6
        234 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0961 ordered_query1882
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 28 23 6
        174 3 6 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0966 ordered_query1547
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0395_1460 :
    rowColumnCheck integerGrams directData pair0395 1460 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair1460
    1460 pair_query1460.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair1460
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair1460
      6 14 27 29 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0395.permutations pair_query1460.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair1460
        395 1460 68 1 12 15 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query1460
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 27 29 14
        170 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0429 ordered_query1957
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 29 27 14
        238 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0431 ordered_query1823
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 27 29 6
        238 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0965 ordered_query1949
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 29 27 6
        170 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0967 ordered_query1815
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0395_1580 :
    rowColumnCheck integerGrams directData pair0395 1580 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair1580
    1580 pair_query1580.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair1580
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair1580
      6 14 30 35 0
      0 0 0 0
      pair_query0395.permutations pair_query1580.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair1580
        395 1580 68 1 12 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query1580
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 30 35 14
        172 3 2 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0432 ordered_query2359
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 35 30 14
        232 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0437 ordered_query2024
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 30 35 6
        232 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0968 ordered_query2351
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 35 30 6
        172 3 6 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0973 ordered_query2016
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0395_1719 :
    rowColumnCheck integerGrams directData pair0395 1719 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair1719
    1719 pair_query1719.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair1719
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair1719
      6 14 34 36 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0395.permutations pair_query1719.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair1719
        395 1719 68 1 12 16 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query1719
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 34 36 14
        168 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0436 ordered_query2426
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 36 34 14
        236 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0438 ordered_query2292
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 34 36 6
        236 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0972 ordered_query2418
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 36 34 6
        168 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0974 ordered_query2284
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0395_1818 :
    rowColumnCheck integerGrams directData pair0395 1818 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair1818
    1818 pair_query1818.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair1818
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair1818
      6 14 37 42 0
      0 0 0 0
      pair_query0395.permutations pair_query1818.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair1818
        395 1818 68 1 12 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query1818
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 37 42 14
        141 3 2 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0439 ordered_query2828
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 42 37 14
        201 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0444 ordered_query2493
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 37 42 6
        201 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0975 ordered_query2820
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 42 37 6
        141 3 6 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0980 ordered_query2485
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0395_1929 :
    rowColumnCheck integerGrams directData pair0395 1929 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair1929
    1929 pair_query1929.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair1929
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair1929
      6 14 41 43 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0395.permutations pair_query1929.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair1929
        395 1929 68 1 12 17 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query1929
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 41 43 14
        137 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0443 ordered_query2895
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 43 41 14
        205 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0445 ordered_query2761
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 41 43 6
        205 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0979 ordered_query2887
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 43 41 6
        137 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0981 ordered_query2753
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0395_2073 :
    rowColumnCheck integerGrams directData pair0395 2073 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair2073
    2073 pair_query2073.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair2073
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair2073
      6 14 47 52 0
      0 0 0 0
      pair_query0395.permutations pair_query2073.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair2073
        395 2073 68 1 12 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query2073
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 47 52 14
        157 3 2 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0449 ordered_query3498
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 52 47 14
        217 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0454 ordered_query3163
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 47 52 6
        217 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0985 ordered_query3490
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 52 47 6
        157 3 6 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0990 ordered_query3155
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0395_2144 :
    rowColumnCheck integerGrams directData pair0395 2144 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair2144
    2144 pair_query2144.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair2144
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair2144
      6 14 51 53 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0395.permutations pair_query2144.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair2144
        395 2144 68 1 12 18 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query2144
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 51 53 14
        153 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0453 ordered_query3565
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 53 51 14
        221 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0455 ordered_query3431
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 51 53 6
        221 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0989 ordered_query3557
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 53 51 6
        153 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0991 ordered_query3423
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0395_2228 :
    rowColumnCheck integerGrams directData pair0395 2228 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair2228
    2228 pair_query2228.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair2228
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair2228
      6 14 57 62 0
      0 0 0 0
      pair_query0395.permutations pair_query2228.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair2228
        395 2228 68 1 12 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query2228
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 57 62 14
        156 3 2 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0459 ordered_query4168
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 62 57 14
        216 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0464 ordered_query3833
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 57 62 6
        216 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0995 ordered_query4160
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 62 57 6
        156 3 6 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1000 ordered_query3825
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0395_2259 :
    rowColumnCheck integerGrams directData pair0395 2259 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair2259
    2259 pair_query2259.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair2259
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair2259
      6 14 61 63 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0395.permutations pair_query2259.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair2259
        395 2259 68 1 12 19 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query2259
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 61 63 14
        152 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0463 ordered_query4235
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 63 61 14
        220 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0465 ordered_query4101
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 61 63 6
        220 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0999 ordered_query4227
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 63 61 6
        152 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1001 ordered_query4093
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0396_0009 :
    rowColumnCheck integerGrams directData pair0396 9 = true := by
  apply row_decoded_column integerGrams directData pair0396 pair0009
    9 pair_query0009.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0396 pair0009
    23865452385123749400000000000 0 4
    ((-43959003320686355992444273920) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0396 pair0009
      6 15 0 9 (-43959003320686355992444273920)
      (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520)
      pair_query0396.permutations pair_query0009.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0396 pair0009
        396 9 76 2 12 0 14
        (-1) 1 43959003320686355992444273920 (-43959003320686355992444273920)
        _ _ IntegerQuarticData.holo2 pair_query0396 pair_query0009
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 0 9 15
        140 2 17 22 28
        1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query0402 ordered_query0618
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 9 0 15
        192 2 26 0 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query0411 ordered_query0015
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0728 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 0 9 6
        192 2 17 23 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query1005 ordered_query0609
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 9 0 6
        140 2 27 0 28
        (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query1014 ordered_query0006
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0756 (by decide +kernel))
  · exact scalar056_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
