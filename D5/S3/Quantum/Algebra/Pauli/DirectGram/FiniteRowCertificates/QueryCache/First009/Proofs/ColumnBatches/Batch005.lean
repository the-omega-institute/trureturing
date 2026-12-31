/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First009/Proofs/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First009/Proofs/ColumnBatches/Batch005.coefficient_0571_0137
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Entries024Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0571_0137 :
    rowColumnCheck integerGrams directData pair0571 137 = true := by
  apply row_decoded_column integerGrams directData pair0571 pair0137
    137 pair_query0137.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair0137
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0571 pair0137
      9 13 2 6 0
      0 0 0 0
      pair_query0571.permutations pair_query0137.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0571 pair0137
        571 137 4 1 11 2 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0571 pair_query0137
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 2 6 13
        196 2 19 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0605 ordered_query0415
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0554 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 6 2 13
        192 2 23 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0609 ordered_query0147
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0652 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 2 6 9
        192 2 19 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0873 ordered_query0411
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 6 2 9
        196 2 27 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0877 ordered_query0143
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0764 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0571_0202 :
    rowColumnCheck integerGrams directData pair0571 202 = true := by
  apply row_decoded_column integerGrams directData pair0571 pair0202
    202 pair_query0202.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair0202
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0571 pair0202
      9 13 3 7 0
      0 0 0 0
      pair_query0571.permutations pair_query0202.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0571 pair0202
        571 202 4 1 11 3 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0571 pair_query0202
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 3 7 13
        204 2 18 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0606 ordered_query0482
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 7 3 13
        200 2 22 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0610 ordered_query0214
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0625 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 3 7 9
        200 2 18 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0874 ordered_query0478
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 7 3 9
        204 2 26 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0878 ordered_query0210
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0571_0512 :
    rowColumnCheck integerGrams directData pair0571 512 = true := by
  apply row_decoded_column integerGrams directData pair0571 pair0512
    512 pair_query0512.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair0512
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0571 pair0512
      9 13 8 12 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0571.permutations pair_query0512.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0571 pair0512
        571 512 4 1 11 10 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0571 pair_query0512
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 8 12 13
        8 1 12 3 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0611 ordered_query0817
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0483 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 12 8 13
        12 2 21 20 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0615 ordered_query0549
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 8 12 9
        12 2 25 24 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0879 ordered_query0813
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0724 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 12 8 9
        8 1 13 2 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0883 ordered_query0545
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0522 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0571_0571 :
    rowColumnCheck integerGrams directData pair0571 571 = true := by
  apply row_decoded_column integerGrams directData pair0571 pair0571
    571 pair_query0571.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair0571
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0571 pair0571
      9 13 9 13 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query0571.permutations pair_query0571.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0571 pair0571
        571 571 4 1 11 11 20
        1 1 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query0571 pair_query0571
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 9 13 13
        0 0 9 13 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query0612 ordered_query0884
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0616 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 13 9 13
        4 1 21 21 40
        1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query0616 ordered_query0616
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0861 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 9 13 9
        4 1 31 31 40
        1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query0880 ordered_query0880
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 13 9 9
        0 0 13 9 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query0884 ordered_query0612
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0880 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_0571_0629 :
    rowColumnCheck integerGrams directData pair0571 629 = true := by
  apply row_decoded_column integerGrams directData pair0571 pair0629
    629 pair_query0629.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair0629
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0571 pair0629
      9 13 10 14 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query0571.permutations pair_query0629.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0571 pair0629
        571 629 4 1 11 12 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query0571 pair_query0629
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 10 14 13
        128 1 32 23 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0613 ordered_query0951
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 14 10 13
        132 2 23 22 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0617 ordered_query0683
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0666 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 10 14 9
        132 2 27 26 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0881 ordered_query0947
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0782 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 14 10 9
        128 1 33 22 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0885 ordered_query0679
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1342 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_0571_0686 :
    rowColumnCheck integerGrams directData pair0571 686 = true := by
  apply row_decoded_column integerGrams directData pair0571 pair0686
    686 pair_query0686.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair0686
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0571 pair0686
      9 13 11 15 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query0571.permutations pair_query0686.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0571 pair0686
        571 686 4 1 11 13 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query0571 pair_query0686
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 11 15 13
        136 1 22 33 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0614 ordered_query1018
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0913 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 15 11 13
        140 2 22 23 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0618 ordered_query0750
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 11 15 9
        140 2 26 27 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0882 ordered_query1014
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 15 11 9
        136 1 23 32 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0886 ordered_query0746
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0952 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_0571_0956 :
    rowColumnCheck integerGrams directData pair0571 956 = true := by
  apply row_decoded_column integerGrams directData pair0571 pair0956
    956 pair_query0956.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair0956
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0571 pair0956
      9 13 16 20 0
      0 0 0 0
      pair_query0571.permutations pair_query0956.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0571 pair0956
        571 956 4 1 11 4 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0571 pair_query0956
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 16 20 13
        78 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0619 ordered_query1353
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 20 16 13
        74 3 5 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0623 ordered_query1085
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 16 20 9
        74 3 2 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0887 ordered_query1349
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 20 16 9
        78 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0891 ordered_query1081
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0571_1198 :
    rowColumnCheck integerGrams directData pair0571 1198 = true := by
  apply row_decoded_column integerGrams directData pair0571 pair1198
    1198 pair_query1198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair1198
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0571 pair1198
      9 13 21 22 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0571.permutations pair_query1198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0571 pair1198
        571 1198 4 1 11 14 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0571 pair_query1198
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 21 22 13
        10 2 3 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0624 ordered_query1487
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 22 21 13
        14 3 5 12 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0625 ordered_query1420
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 21 22 9
        14 3 6 13 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0892 ordered_query1483
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 22 21 9
        10 2 4 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0893 ordered_query1416
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0124 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0571_1292 :
    rowColumnCheck integerGrams directData pair0571 1292 = true := by
  apply row_decoded_column integerGrams directData pair0571 pair1292
    1292 pair_query1292.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair1292
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0571 pair1292
      9 13 23 27 0
      0 0 0 0
      pair_query0571.permutations pair_query1292.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0571 pair1292
        571 1292 4 1 11 5 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0571 pair_query1292
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 23 27 13
        110 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0626 ordered_query1822
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 27 23 13
        106 3 5 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0630 ordered_query1554
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 23 27 9
        106 3 2 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0894 ordered_query1818
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 27 23 9
        110 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0898 ordered_query1550
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0571_1499 :
    rowColumnCheck integerGrams directData pair0571 1499 = true := by
  apply row_decoded_column integerGrams directData pair0571 pair1499
    1499 pair_query1499.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair1499
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0571 pair1499
      9 13 28 29 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0571.permutations pair_query1499.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0571 pair1499
        571 1499 4 1 11 15 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0571 pair_query1499
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 28 29 13
        42 2 3 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0631 ordered_query1956
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 29 28 13
        46 3 5 12 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0632 ordered_query1889
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 28 29 9
        46 3 6 13 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0899 ordered_query1952
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 29 28 9
        42 2 4 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0900 ordered_query1885
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0124 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0571_1579 :
    rowColumnCheck integerGrams directData pair0571 1579 = true := by
  apply row_decoded_column integerGrams directData pair0571 pair1579
    1579 pair_query1579.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair1579
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0571 pair1579
      9 13 30 34 0
      0 0 0 0
      pair_query0571.permutations pair_query1579.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0571 pair1579
        571 1579 4 1 11 6 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0571 pair_query1579
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 30 34 13
        108 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0633 ordered_query2291
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 34 30 13
        104 3 5 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0637 ordered_query2023
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 30 34 9
        104 3 2 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0901 ordered_query2287
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 34 30 9
        108 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0905 ordered_query2019
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0571_1751 :
    rowColumnCheck integerGrams directData pair0571 1751 = true := by
  apply row_decoded_column integerGrams directData pair0571 pair1751
    1751 pair_query1751.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair1751
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0571 pair1751
      9 13 35 36 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0571.permutations pair_query1751.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0571 pair1751
        571 1751 4 1 11 16 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0571 pair_query1751
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 35 36 13
        40 2 3 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0638 ordered_query2425
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 36 35 13
        44 3 5 12 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0639 ordered_query2358
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 35 36 9
        44 3 6 13 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0906 ordered_query2421
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 36 35 9
        40 2 4 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0907 ordered_query2354
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0124 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0571_1817 :
    rowColumnCheck integerGrams directData pair0571 1817 = true := by
  apply row_decoded_column integerGrams directData pair0571 pair1817
    1817 pair_query1817.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair1817
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0571 pair1817
      9 13 37 41 0
      0 0 0 0
      pair_query0571.permutations pair_query1817.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0571 pair1817
        571 1817 4 1 11 7 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0571 pair_query1817
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 37 41 13
        77 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0640 ordered_query2760
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 41 37 13
        73 3 5 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0644 ordered_query2492
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 37 41 9
        73 3 2 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0908 ordered_query2756
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 41 37 9
        77 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0912 ordered_query2488
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0571_1954 :
    rowColumnCheck integerGrams directData pair0571 1954 = true := by
  apply row_decoded_column integerGrams directData pair0571 pair1954
    1954 pair_query1954.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair1954
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0571 pair1954
      9 13 42 43 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0571.permutations pair_query1954.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0571 pair1954
        571 1954 4 1 11 17 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0571 pair_query1954
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 42 43 13
        9 2 3 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0645 ordered_query2894
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 43 42 13
        13 3 5 12 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0646 ordered_query2827
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 42 43 9
        13 3 6 13 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0913 ordered_query2890
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 43 42 9
        9 2 4 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0914 ordered_query2823
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0124 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0571_2072 :
    rowColumnCheck integerGrams directData pair0571 2072 = true := by
  apply row_decoded_column integerGrams directData pair0571 pair2072
    2072 pair_query2072.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair2072
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0571 pair2072
      9 13 47 51 0
      0 0 0 0
      pair_query0571.permutations pair_query2072.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0571 pair2072
        571 2072 4 1 11 8 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0571 pair_query2072
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 47 51 13
        93 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0650 ordered_query3430
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 51 47 13
        89 3 5 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0654 ordered_query3162
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 47 51 9
        89 3 2 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0918 ordered_query3426
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 51 47 9
        93 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0922 ordered_query3158
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0571_2159 :
    rowColumnCheck integerGrams directData pair0571 2159 = true := by
  apply row_decoded_column integerGrams directData pair0571 pair2159
    2159 pair_query2159.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair2159
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0571 pair2159
      9 13 52 53 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0571.permutations pair_query2159.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0571 pair2159
        571 2159 4 1 11 18 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0571 pair_query2159
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 52 53 13
        25 2 3 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0655 ordered_query3564
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 53 52 13
        29 3 5 12 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0656 ordered_query3497
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 52 53 9
        29 3 6 13 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0923 ordered_query3560
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 53 52 9
        25 2 4 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0924 ordered_query3493
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0124 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0571_2227 :
    rowColumnCheck integerGrams directData pair0571 2227 = true := by
  apply row_decoded_column integerGrams directData pair0571 pair2227
    2227 pair_query2227.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair2227
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0571 pair2227
      9 13 57 61 0
      0 0 0 0
      pair_query0571.permutations pair_query2227.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0571 pair2227
        571 2227 4 1 11 9 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0571 pair_query2227
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 57 61 13
        92 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0660 ordered_query4100
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 61 57 13
        88 3 5 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0664 ordered_query3832
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 57 61 9
        88 3 2 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0928 ordered_query4096
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 61 57 9
        92 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0932 ordered_query3828
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0571_2264 :
    rowColumnCheck integerGrams directData pair0571 2264 = true := by
  apply row_decoded_column integerGrams directData pair0571 pair2264
    2264 pair_query2264.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0571 pair2264
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0571 pair2264
      9 13 62 63 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0571.permutations pair_query2264.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0571 pair2264
        571 2264 4 1 11 19 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0571 pair_query2264
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 62 63 13
        24 2 3 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0665 ordered_query4234
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 63 62 13
        28 3 5 12 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0666 ordered_query4167
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 62 63 9
        28 3 6 13 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0933 ordered_query4230
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 63 62 9
        24 2 4 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0934 ordered_query4163
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0124 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0572_0007 :
    rowColumnCheck integerGrams directData pair0572 7 = true := by
  apply row_decoded_column integerGrams directData pair0572 pair0007
    7 pair_query0007.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0572 pair0007
    23865452385123749400000000000 0 (-4)
    (43959003320686355992444273920 + (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0572 pair0007
      9 14 0 7 43959003320686355992444273920
      12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520
      pair_query0572.permutations pair_query0007.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0572 pair0007
        572 7 132 2 13 0 14
        (-1) 1 (-43959003320686355992444273920) 43959003320686355992444273920
        _ _ IntegerQuarticData.holo2 pair_query0572 pair_query0007
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 0 7 14
        76 2 17 23 28
        1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query0603 ordered_query0483
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 7 0 14
        200 2 22 0 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query0610 ordered_query0014
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0616 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 0 7 9
        200 2 17 27 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query0938 ordered_query0478
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 7 0 9
        76 2 26 0 28
        (-1) 1 (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query0945 ordered_query0009
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0728 (by decide +kernel))
  · exact scalar056_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
